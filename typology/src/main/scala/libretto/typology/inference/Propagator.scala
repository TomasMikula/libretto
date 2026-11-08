package libretto.typology.inference

import libretto.lambda.{Extractor, Partitioning}
import libretto.lambda.util.SourcePos
import libretto.scaletto.StarterKit.{|| as |, *}
import scala.annotation.targetName

trait Propagator[F[_], T, V] {
  type Wire
  type Outlet

  def ctor: F[Wire] -⚬ Wire
  def ctorO: F[Outlet] -⚬ Outlet
  def merge: (Wire |*| Wire) -⚬ Wire
  def split: Wire -⚬ (Wire |*| Wire)
  def drain: Wire -⚬ Outlet
  def peek: Outlet -⚬ (F[Outlet] |+| Outlet)
  def write: Outlet -⚬ Val[T]
  def close: Wire -⚬ Done
  def probe(v: V): One -⚬ (Wire |*| Val[T])

  def output: Wire -⚬ Val[T] = drain > write

  trait Nested {
    val propagator: Propagator[F, T, V]

    def lower: propagator.Outlet -⚬ Wire
    def unnest: propagator.Wire -⚬ Wire
  }

  def nested: Nested
}

object Propagator {

  def instance[F[_], T, V](
    freeVar: V => T,
    mismatch: (T, T) => T,
    forbiddenSelfRef: V => T,
  )(using Unifiable[F, T], Ordering[V]): Propagator[F, T, V] =
    val labels = Labels[V]
    PropagatorImpl[F, T, labels.Label, V](
      labels,
      summon[Unifiable[F, T]],
      splitTypeParam = labels.split,
      typeParamLink = labels.split,
      outputTypeParam = labels.unwrapOriginal > mapVal(freeVar),
      mismatch = mismatch,
      forbiddenSelfRef = labels.unwrapOriginal > mapVal(forbiddenSelfRef),
    )
}

private[inference] object PropagatorImpl {
  def apply[F[_], T, P, V](
    labels: Labels[V],
    F: Unifiable[F, T],
    splitTypeParam: P -⚬ (P |*| P),
    typeParamLink: labels.Label -⚬ (P |*| P),
    outputTypeParam: P -⚬ Val[T],
    mismatch: (T, T) => T,
    forbiddenSelfRef: labels.Label -⚬ Val[T],
  )(using
    Junction.Positive[P],
  ): PropagatorImpl[F, T, P, V, labels.type] =
    new PropagatorImpl(
      labels,
      F,
      splitTypeParam,
      typeParamLink,
      outputTypeParam,
      mismatch,
      forbiddenSelfRef,
    )
}

private[inference] class PropagatorImpl[
  F[_],
  T,
  P,
  V,
  Lbls <: Labels[V],
](
  val labels: Lbls,
  F: Unifiable[F, T],
  splitTypeParam: P -⚬ (P |*| P),
  typeParamLink: labels.Label -⚬ (P |*| P),
  outputTypeParam: P -⚬ Val[T],
  mismatch: (T, T) => T,
  forbiddenSelfRef: labels.Label -⚬ Val[T],
)(using
  Junction.Positive[P],
) extends Propagator[F, T, V] { self =>
  import labels.Label

  private type OutletF[X] = OneOf
    [ "Constructor"      :: F[X]
    | "Abstract"         :: P
    | "Mismatch"         :: (F[X] |*| F[X])
    | "ForbiddenSelfRef" :: Label
    ]

  override opaque type Outlet = Rec[OutletF]

  object Refinement {
    opaque type Request[T] = -[Response[T]]

    opaque type Response[T] = OneOf
      [ "Granted"  :: T
      | "Declined" :: -[Outlet]
      ]

    object Response {
      def Granted[T] : Extractor[-⚬, |*|, Response[T], T]         = OneOf.partition[Response[T]]["Granted"]
      def Declined[T]: Extractor[-⚬, |*|, Response[T], -[Outlet]] = OneOf.partition[Response[T]]["Declined"]
    }
    import Response.*

    def makeRequest[T]: One -⚬ (Request[T] |*| Response[T]) =
      forevert

    extension [T](req: $[Request[T]]) {
      infix def grant(t: $[T])(using SourcePos, LambdaContext): $[One] =
        Granted(t) supplyTo req

      def decline(using SourcePos, LambdaContext): $[Outlet] =
        die(req contramap Declined.reinject)

      @targetName("closeRefinementRequest")
      def close(using SourcePos, LambdaContext): $[Done] =
        Outlet.close(req.decline)
    }

    extension [T](resp: $[Response[T]])
      def mapWith[X, U](f: (X |*| T) -⚬ U)(x: $[X])(using SourcePos, LambdaContext)(using X: Closeable[X]): $[Response[U]] =
        given Junction.Positive[-[Outlet]] = Junction.Positive.insideInversion[Outlet]
        switch(resp)
          .is { case Granted(t)  => Granted(f(x |*| t)) }
          .is { case Declined(t) => Declined(t waitFor X.close(x)) }
          .end
  }

  import Refinement.Response.{Declined, Granted}

  type Negotiation[T] = OneOf
    [ "Preliminary" :: Negotiation.Preliminary[T]
    | "Request"     :: Negotiation.Request[T]
    ]

  object Negotiation {
    // send forth a preliminary label; the type that comes afterwards will be more refined than the given label
    type Preliminary[T] = Label |*| T

    // request a refinement. The response sent back must be more refined that the given label
    type Request[T] = Label |*| Refinement.Request[T]

    def Preliminary[T] = OneOf.partition[Negotiation[T]]["Preliminary"]
    def Request[T]     = OneOf.partition[Negotiation[T]]["Request"]
  }

  import Negotiation.*

  private type WireF[Wire] = OneOf
    [ "Constructor"      :: F[Wire]
    | "Broker"           :: Negotiation[Wire]
    | "Mismatch"         :: (F[Outlet] |*| F[Outlet]) // outlets b/c no more refinement from outside allowed
    | "ForbiddenSelfRef" :: Label
    ]

  override opaque type Wire = Rec[WireF]

  private val tpPartitioning =
    recPartitioning[WireF](OneOf.partition[WireF[Wire]])

  private val Constructor      = OneOf.extractorOf(tpPartitioning)("Constructor")
  private val Broker           = OneOf.extractorOf(tpPartitioning)("Broker")
  private val Mismatch         = OneOf.extractorOf(tpPartitioning)("Mismatch")
  private val ForbiddenSelfRef = OneOf.extractorOf(tpPartitioning)("ForbiddenSelfRef")

  private val refinementRequest: (Label |*| Refinement.Request[Wire]) -⚬ Wire =
    sharedCode {
      Negotiation.Request.reinject > Broker.reinject
    }

  private val preliminary: (Label |*| Wire) -⚬ Wire =
    sharedCode {
      Negotiation.Preliminary.reinject > Broker.reinject
    }

  override val ctor: F[Wire] -⚬ Wire =
    Constructor.reinject

  override val ctorO: F[Outlet] -⚬ Outlet =
    Outlet.Constructor.reinject

  private lazy val makeAbstractType: Label -⚬ (Wire |*| Refinement.Response[Wire]) =
    sharedCode {
      λ { case +(lbl) =>
        val req |*| resp = constant(Refinement.makeRequest[Wire])
        refinementRequest(lbl |*| req) |*| resp.mapWith(occursCheck)(lbl)
      }
    }

  private lazy val occursCheck: (Label |*| Wire) -⚬ Wire =
    sharedCode {
      λ.rec { self =>
        { case lbl0 |*| t =>
          switch(t)
            .is { case Broker(Negotiation.Request(lbl |*| req)) =>
              switch( labels.testEqual(lbl0 |*| lbl) )
                .is { case InL(+(l)) => // forbidden label found
                  val t1 = ForbiddenSelfRef(l)
                  val t2 = ForbiddenSelfRef(l)
                  returning(t1, req grant t2)
                }
                .is { case InR(lbl0 |*| lbl) =>
                  refinementRequest(lbl.waitFor(labels.neglect(lbl0)) |*| req)
                }
                .end
            }
            .is { case Broker(Negotiation.Preliminary(lbl |*| t)) =>
              switch( labels.testEqual(lbl0 |*| lbl) )
                .is { case InL(l) => // forbidden label found
                  returning(
                    ForbiddenSelfRef(l),
                    hackyDiscard(close(t)),
                  )
                }
                .is { case InR(lbl0 |*| lbl) =>
                  preliminary(lbl |*| self(lbl0 |*| t))
                }
                .end
            }
            .is { case Constructor(ft) =>
              Constructor(F.mapWith[Label, Wire, Wire](self)(lbl0 |*| ft))
            }
            .is { case Mismatch(ft |*| fu) =>
              Mismatch(ft.waitForF(labels.neglect(lbl0)) |*| fu)
            }
            .is { case ForbiddenSelfRef(lbl) =>
              ForbiddenSelfRef(lbl waitFor labels.neglect(lbl0))
            }
            .end
        }
      }
    }

  override lazy val merge: (Wire |*| Wire) -⚬ Wire =
    sharedCode {
      λ.rec { self => a_b =>
        val merge: $[Unlimited[(Wire |*| Wire) =⚬ Wire]] =
          Unlimited(self).map(fun)
        val split: $[Unlimited[Wire =⚬ (Wire |*| Wire)]] =
          Unlimited(merge).map(split_)
        merge_(split)(a_b)
      }
    }

  override lazy val split: Wire -⚬ (Wire |*| Wire) =
    sharedCode {
      λ.rec { self => a =>
        val split: $[Unlimited[Wire =⚬ (Wire |*| Wire)]] =
          Unlimited(self).map(fun)
        val merge: $[Unlimited[(Wire |*| Wire) =⚬ Wire]] =
          Unlimited(split).map(merge_)
        split_(merge)(a)
      }
    }

  private lazy val merge_ : (
    /* split: */ Unlimited[Wire =⚬ (Wire |*| Wire)]
  ) -⚬ (
    (Wire |*| Wire) =⚬ Wire
  ) =
    sharedCode {
      λ { case *(split) =>
        λ.closure.rec { self =>
          val merge: $[Optionally[(Wire |*| Wire) =⚬ Wire]] =
            Optionally(self).map(fun) match { case ?(m) => m }

          val splitOpt =
            split.optionally

          { case a |*| b =>
            switch(a |*| b)
              .is { case Broker(a)  |*| Broker(b)      => mergeNegotiations(merge, splitOpt)(a, b) }
              .is { case Broker(a)  |*| Constructor(b) => mergeConcreteAbstract(merge, splitOpt)(b, a) }
              .is { case Constructor(a) |*| Broker(b)  => mergeConcreteAbstract(merge, splitOpt)(a, b) }
              .is { case Constructor(a) |*| Constructor(b) =>
                switch(F.merge(self)(a |*| b))
                  .is { case InR(c) => Constructor(c) }
                  .is { case InL(a |*| b) => Mismatch(F.map(subroutine(drain))(a) |*| F.map(subroutine(drain))(b)) }
                  .end
              }
              .is { case ForbiddenSelfRef(lbl) |*| b => ForbiddenSelfRef(lbl waitFor close(b)) }
              .is { case a |*| ForbiddenSelfRef(lbl) => ForbiddenSelfRef(lbl waitFor close(a)) }
              .is { case Mismatch(x |*| y) |*| b => Mismatch(x.waitForF(close(b)) |*| y) }
              .is { case a |*| Mismatch(x |*| y) => Mismatch(x.waitForF(close(a)) |*| y) }
              .end
          }
        }
      }
    }

  private def mergeNegotiations(
    merge: $[Optionally[(Wire |*| Wire) =⚬ Wire]],
    split: $[Optionally[Wire =⚬ (Wire |*| Wire)]],
  )(
    a: $[Negotiation[Wire]],
    b: $[Negotiation[Wire]],
  )(using
    LambdaContext
  ): $[Wire] = split match { case ?(split) =>
    switch( a |*| b )
      .is { case Request(a)     |*| Request(b)     => mergeRequests(merge, split)(a, b) }
      .is { case Request(a)     |*| Preliminary(b) => mergeRequestPreliminary(merge, split)(a, b) }
      .is { case Preliminary(a) |*| Request(b)     => mergeRequestPreliminary(merge, split)(b, a) }
      .is { case Preliminary(a) |*| Preliminary(b) => mergePreliminaries(merge.get)(a |*| b) }
      .end
  }

  /** Ignores the input via a (local) deadlock. */
  private val hackyDiscard: Done -⚬ One =
    sharedCode {
      λ { d0 =>
        val n |*| d1 = constant(lInvertSignal)
        val d = join(d0 |*| d1)
        rInvertSignal(d |*| n)
      }
    }

  private def mergeRequests(
    merge: $[Optionally[(Wire |*| Wire) =⚬ Wire]],
    split: $[Optionally[Wire =⚬ (Wire |*| Wire)]],
  )(
    nr1: $[Negotiation.Request[Wire]],
    nr2: $[Negotiation.Request[Wire]],
  )(using
    LambdaContext,
  ): $[Wire] = (merge, split) match { case (?(merge), ?(split)) =>
    val aLbl |*| aReq = nr1
    val bLbl |*| bReq = nr2
    switch( labels.compare(aLbl |*| bLbl) )
      .is { case InL(lbl) =>
        // Labels are same, i.e. both refer to the same type.
        // Propagate one (arbitrary) of them, close the other.
        returning(
          refinementRequest(lbl |*| aReq),
          hackyDiscard(bReq.close),
        )
      }
      .is { case InR(res) =>
        val go: $[(Negotiation.Request[Wire] |*| Refinement.Request[Wire]) =⚬ Wire] =
          λ.closure { case absTp |*| bReq =>
            val t1 |*| t2 = splitRequest(merge, split)(absTp)
            returning(t1, bReq grant t2)
          }

        switch(res)
          .is { case InL(aLbl)  => go(aLbl |*| aReq |*| bReq) }
          .is { case InR(bLbl) => go(bLbl |*| bReq |*| aReq) }
          .end
      }
      .end
  }

  private def mergeRequestPreliminary(
    merge: $[Optionally[(Wire |*| Wire) =⚬ Wire]],
    split: $[Optionally[Wire =⚬ (Wire |*| Wire)]],
  )(
    r1: $[Negotiation.Request[Wire]],
    r2: $[Negotiation.Preliminary[Wire]],
  )(using
    LambdaContext
  ): $[Wire] = (merge, split) match { case (?(merge), ?(split)) =>
    val aLbl |*| aReq = r1
    val bLbl |*| b = r2
    val bl1 |*| bl2 = labels.split(bLbl)
    switch( labels.compare(aLbl |*| bl1) )
      .is { case InL(lbl) =>
        // Labels are equal, refer to the same type.
        // Close the refinement request, propagate the preliminary.
        returning(
          preliminary(bl2.waitFor(labels.neglect(lbl)) |*| b),
          hackyDiscard(aReq.close),
        )
      }
      .is { case InR(InL(aLbl)) =>
        // refinement request wins over preliminary,
        // but must still propagate the preliminary immediately
        preliminary(bl2 |*| merge.get(refinementRequest(aLbl |*| aReq) |*| b))
      }
      .is { case InR(InR(bLbl)) =>
        // preliminary refines the refinement request
        val t1 |*| t2 = split.get(preliminary(bLbl |*| b))
        returning(
          t1 absorbLabel bl2,
          aReq grant t2,
        )
      }
      .end
  }

  private def mergePreliminaries(
    merge: $[(Wire |*| Wire) =⚬ Wire],
  )(using
    LambdaContext,
  ): $[(Negotiation.Preliminary[Wire] |*| Negotiation.Preliminary[Wire]) =⚬ Wire] =
    λ.closure { case (aLbl |*| a) |*| (bLbl |*| b) =>
      switch( labels.compare(aLbl |*| bLbl) )
        .is { case InL(lbl) =>
          // labels are same
          preliminary(lbl |*| merge(a |*| b))
        }
        .is { case InR(InL(aLbl)) =>
          val al1 |*| al2 = labels.split(aLbl)
          val a1 = preliminary(al1 |*| a) // winner (`a`) must keep checking for its own label in the loser (`b`)
          preliminary(al2 |*| merge(a1 |*| b))
        }
        .is { case InR(InR(bLbl)) =>
          val bl1 |*| bl2 = labels.split(bLbl)
          val b1 = preliminary(bl1 |*| b) // winner (`b`) must keep checking for its own label in the loser (`a`)
          preliminary(bl2 |*| merge(a |*| b1))
        }
        .end
    }

  private def mergeConcreteAbstract(
    merge: $[Optionally[(Wire |*| Wire) =⚬ Wire]],
    split: $[Optionally[Wire =⚬ (Wire |*| Wire)]],
  )(
    a: $[F[Wire]],
    b: $[Negotiation[Wire]],
  )(using
    LambdaContext
  ): $[Wire] = (merge, split) match { case (?(merge), ?(split)) =>
    switch(b)
      .is { case Request(lbl |*| req) =>
        val a1 |*| a2 = split.get(Constructor(a) absorbLabel lbl)
        returning(a1, req grant a2)
      }
      .is { case Preliminary(lbl |*| b) =>
        preliminary(lbl |*| merge.get(Constructor(a) |*| b))
      }
      .end
  }

  private lazy val split_ : (
    /* merge: */ Unlimited[(Wire |*| Wire) =⚬ Wire]
  ) -⚬ (
    Wire =⚬ (Wire |*| Wire)
  ) =
    sharedCode {
      λ { case *(merge) =>
        λ.closure.rec { self => t =>
          switch(t)
            .is { case Broker(Request(req)) =>
              splitRequest(
                merge.optionally,
                Optionally(self).map(fun)
              )(req)
            }
            .is { case Broker(Preliminary(lbl |*| t)) =>
              val l1 |*| l2 = labels.split(lbl)
              val t1 |*| t2 = self(t)
              preliminary(l1 |*| t1) |*| preliminary(l2 |*| t2)
            }
            .is { case Constructor(ft) =>
              val ft1 |*| ft2 = F.split(self)(ft)
              Constructor(ft1) |*| Constructor(ft2)
            }
            .is { case Mismatch(ft |*| fu) =>
              val ft1 |*| ft2 = F.split(subroutine(Outlet.split))(ft)
              val fu1 |*| fu2 = F.split(subroutine(Outlet.split))(fu)
              Mismatch(ft1 |*| fu1) |*| Mismatch(ft2 |*| fu2)
            }
            .is { case ForbiddenSelfRef(+(lbl)) =>
              ForbiddenSelfRef(lbl) |*| ForbiddenSelfRef(lbl)
            }
            .end
        }
      }
    }

  private def splitRequest(
    merge: $[Optionally[(Wire |*| Wire) =⚬ Wire]],
    split: $[Optionally[Wire =⚬ (Wire |*| Wire)]],
  )(
    nr: $[Negotiation.Request[Wire]]
  )(using
    LambdaContext
  ):
    $[Wire |*| Wire]
  = (merge, split) match { case (?(merge), ?(split)) =>
    val lbl |*| req = nr
    val l1 |*| l2 = labels.split(lbl)
    val t1 |*| resp1 = makeAbstractType(l1)
    val t2 |*| resp2 = makeAbstractType(l2)
    returning(
      t1 |*| t2,
      switch(resp1 |*| resp2)
        .is { case Granted(t1) |*| Granted(t2) =>
          req grant merge.get(t1 |*| t2)
        }
        .is { case Granted(t1) |*| Declined(req2) =>
          val t11 |*| t12 = split.get(t1)
          returning(
            req grant t11,
            drain(t12) supplyTo req2,
          )
        }
        .is { case Declined(req1) |*| Granted(t2) =>
          val t21 |*| t22 = split.get(t2)
          returning(
            req grant t21,
            drain(t22) supplyTo req1,
          )
        }
        .is { case Declined(req1) |*| Declined(req2) =>
          val t1 |*| t2 = Outlet.split(req.decline)
          returning(
            t1 supplyTo req1,
            t2 supplyTo req2,
          )
        }
        .end,
    )
  }

  private val internalAwaitPosFst: (Done |*| Wire) -⚬ Wire =
    import Negotiation.{Preliminary, Request}

    sharedCode {
      λ.rec { self =>
        { case d |*| t =>
          switch(t)
            .is { case Broker(Request(lbl |*| req))   => refinementRequest(lbl.waitFor(d) |*| req) }
            .is { case Broker(Preliminary(lbl |*| t)) => preliminary(lbl |*| self(d |*| t)) }
            .is { case Constructor(ft)                => Constructor(F.awaitPosFst(self)(d |*| ft)) }
            .is { case Mismatch(a |*| b)              => Mismatch((a waitForF d) |*| b) }
            .is { case ForbiddenSelfRef(lbl)          => ForbiddenSelfRef(lbl waitFor d) }
            .end
        }
      }
    }

  extension (t: $[Wire]) {
    private infix def absorbLabel(lbl: $[Label])(using SourcePos, LambdaContext): $[Wire] =
      internalAwaitPosFst(labels.neglect(lbl) |*| t)
  }

  extension (ft: $[F[Outlet]]) {
    private infix def waitForF(d: $[Done])(using SourcePos, LambdaContext): $[F[Outlet]] =
      F.awaitPosFst(subroutine(Outlet.awaitPosFst))(d |*| ft)
  }

  override def probe(v: V): One -⚬ (Wire |*| Val[T]) =
    labels.create(v) > abstractTypeTap

  private lazy val abstractTypeTap: Label -⚬ (Wire |*| Val[T]) =
    sharedCode {
      λ { lbl =>
        val l1 |*| l2 = labels.split(lbl)
        val res |*| resp = makeAbstractType(l1)
          res |*| (switch(resp)
            .is { case Granted(t) =>
              output(t) waitFor labels.neglect(l2)
            }
            .is { case Declined(req) =>
              val p1 |*| p2 = typeParamLink(l2)
              val t = outputTypeParam(p1)
              returning(t, Outlet.Abstract(p2) supplyTo req)
            }
            .end
          )
      }
    }

  private lazy val abstractLink: Label -⚬ (Wire |*| Wire) =
    sharedCode {
      λ { lbl =>
        val l1 |*| l2 = labels.split(lbl)
        val l3 |*| l4 = labels.split(l2)
        val t1 |*| resp = makeAbstractType(l1)
        val nt2 |*| t2 = curry(preliminary)(l3)
        returning(
          t1 |*| t2,
          switch(resp)
            .is { case Granted(t) =>
              // TODO: occurs check for `lbl` in `t`
              (t absorbLabel l4) supplyTo nt2
            }
            .is { case Declined(req1) =>
              val l5 |*| l6 = labels.split(l4)
              val t2 |*| resp = makeAbstractType(l5)
              returning(
                switch(resp)
                  .is { case Granted(t) =>
                    // TODO: occurs check for `lbl` in `t`
                    drain(t absorbLabel l6) supplyTo req1
                  }
                  .is { case Declined(req2) =>
                    val p1 |*| p2 = typeParamLink(l6)
                    returning(
                      Outlet.Abstract(p1) supplyTo req1,
                      Outlet.Abstract(p2) supplyTo req2,
                    )
                  }
                  .end,
                t2 supplyTo nt2,
              )
            }
            .end,
        )
      }
    }

  override val close: Wire -⚬ Done =
    import Negotiation.{Preliminary, Request}

    sharedCode {
      λ.rec { self =>
        { t =>
          switch(t)
            .is { case Broker(Request(lbl |*| req)) =>
              joinAll(Outlet.close(req.decline), labels.neglect(lbl))
            }
            .is { case Broker(Preliminary(lbl |*| t)) =>
              join(labels.neglect(lbl) |*| self(t))
            }
            .is { case Constructor(ft) =>
              F.close(self)(ft)
            }
            .is { case Mismatch(ft |*| fu) =>
              join(F.close(subroutine(Outlet.close))(ft) |*| F.close(subroutine(Outlet.close))(fu))
            }
            .is { case ForbiddenSelfRef(lbl) => labels.neglect(lbl) }
            .end
        }
      }
    }

  override lazy val nested: Nested = {
    val nl = labels.nested

    type NLabel  = nl.labels.Label

    type Q = NLabel |*| (-[Wire] |+| Wire)

    val splitQ: Q -⚬ (Q |*| Q) =
      sharedCode {
        λ { case lbl |*| q =>
          val l1 |*| l2 = nl.labels.split(lbl)
          val q1 |*| q2 = switch(q)
            .is { case InL(nt) =>
              val nt1 |*| nt2 = contrapositive(self.merge)(nt) |> distributeInversion
              injectL(nt1) |*| injectL(nt2)
            }
            .is { case InR(t) =>
              val t1 |*| t2 = self.split(t)
              injectR(t1) |*| injectR(t2)
            }
            .end
          (l1 |*| q1) |*| (l2 |*| q2)
        }
      }

    val qLink: NLabel -⚬ (Q |*| Q) =
      sharedCode {
        λ { lbl =>
          val ntp |*| tp = constant(demand[Wire])
          val l1 |*| l2 = nl.labels.split(lbl)
          (l1 |*| injectL(ntp)) |*| (l2 |*| injectR(tp))
        }
      }

    val outputQ: Q -⚬ Val[T] =
      sharedCode {
        λ { case lbl |*| q =>
          switch(q)
            .is { case InL(nt) =>
              val t |*| t0 = abstractTypeTap(nl.lower(lbl))
              returning(t0, t supplyTo nt)
            }
            .is { case InR(t) =>
              self.output(t)
                .waitFor(nl.labels.neglect(lbl))
            }
            .end
        }
      }

    new Nested {
      override val propagator: PropagatorImpl[F, T, Q, V, nl.labels.type] =
        PropagatorImpl[F, T, Q, V](
          nl.labels,
          F,
          splitQ,
          qLink,
          outputQ,
          mismatch,
          nl.lower > forbiddenSelfRef,
        )(using
          Junction.Positive.byFst,
        )

      override val lower: propagator.Outlet -⚬ Wire =
        sharedCode {
          λ.rec { self =>
            switch(_)
              .is { case propagator.Outlet.Abstract(lbl |*| InL(nt)) =>
                val t1 |*| t2 = abstractLink(nl.lower(lbl))
                returning(
                  t1,
                  t2 supplyTo nt,
                )
              }
              .is { case propagator.Outlet.Abstract(lbl |*| InR(t)) =>
                t absorbLabel nl.lower(lbl)
              }
              .is { case propagator.Outlet.Constructor(ft) =>
                Constructor(F.map(self)(ft))
              }
              .is { case propagator.Outlet.Mismatch(ft |*| fu) =>
                Mismatch(F.map(self > drain)(ft) |*| F.map(self > drain)(fu))
              }
              .is { case propagator.Outlet.ForbiddenSelfRef(lbl) =>
                ForbiddenSelfRef(nl.lower(lbl))
              }
              .end
          }
        }

      override val unnest: propagator.Wire -⚬ Wire =
        sharedCode {
          propagator.drain > lower
        }
    }
  }

  override val drain: Wire -⚬ Outlet =
    sharedCode {
      λ.rec { self =>
        import Negotiation.{Preliminary, Request}
        switch(_)
          .is { case Broker(Request(lbl |*| req))   => req.decline waitFor labels.neglect(lbl) }
          .is { case Broker(Preliminary(lbl |*| t)) => self(t absorbLabel lbl) }
          .is { case Constructor(ft)                => Outlet.Constructor(F.map(self)(ft)) }
          .is { case Mismatch(ft |*| fu)            => Outlet.Mismatch(ft |*| fu) }
          .is { case ForbiddenSelfRef(lbl)          => Outlet.ForbiddenSelfRef(lbl) }
          .end
      }
    }

  override val peek: Outlet -⚬ (F[Outlet] |+| Outlet) =
    sharedCode {
      λ { t =>
        switch(t)
          .is { case Outlet.Constructor(ft) => injectL(ft) }
          .is { case t                      => injectR(t) }
          .end
      }
    }

  override val write: Outlet -⚬ Val[T] =
    sharedCode {
      λ.rec { self =>
        { switch(_)
          .is { case Outlet.Abstract(p) => outputTypeParam(p) }
          .is { case Outlet.Constructor(t) => F.output(self)(t) }
          .is { case Outlet.Mismatch(t |*| u) =>
            (F.output(self)(t) ** F.output(self)(u)) |> mapVal(mismatch.tupled)
          }
          .is { case Outlet.ForbiddenSelfRef(lbl) => forbiddenSelfRef(lbl) }
          .end
        }
      }
    }

  object Outlet {
    private val partitioning =
      recPartitioning[OutletF](OneOf.partition[OutletF[Outlet]])

    val Constructor      = OneOf.extractorOf(partitioning)("Constructor")
    val Abstract         = OneOf.extractorOf(partitioning)("Abstract")
    val Mismatch         = OneOf.extractorOf(partitioning)("Mismatch")
    val ForbiddenSelfRef = OneOf.extractorOf(partitioning)("ForbiddenSelfRef")

    val split: Outlet -⚬ (Outlet |*| Outlet) =
      sharedCode {
        λ.rec { self =>
          { t =>
            switch(t)
              .is { case Abstract(p) =>
                val p1 |*| p2 = splitTypeParam(p)
                Abstract(p1) |*| Abstract(p2)
              }
              .is { case Constructor(ft) =>
                val ft1 |*| ft2 = F.split(self)(ft)
                Constructor(ft1) |*| Constructor(ft2)
              }
              .is { case Mismatch(ft |*| fu) =>
                val ft1 |*| ft2 = F.split(self)(ft)
                val fu1 |*| fu2 = F.split(self)(fu)
                Mismatch(ft1 |*| fu1) |*| Mismatch(ft2 |*| fu2)
              }
              .is { case ForbiddenSelfRef(+(lbl)) =>
                ForbiddenSelfRef(lbl) |*| ForbiddenSelfRef(lbl)
              }
              .end
          }
        }
      }

    val close: Outlet -⚬ Done =
      sharedCode {
        λ.rec { self =>
          { switch(_)
            .is { case Abstract(p)           => neglect(outputTypeParam(p)) }
            .is { case Constructor(t)        => F.close(self)(t) }
            .is { case Mismatch(t |*| u)     => join(F.close(self)(t) |*| F.close(self)(u)) }
            .is { case ForbiddenSelfRef(lbl) => labels.neglect(lbl) }
            .end
          }
        }
      }

    val awaitPosFst: (Done |*| Outlet) -⚬ Outlet =
      sharedCode {
        λ.rec { self =>
          { case d |*| t =>
            switch(t)
              .is { case Abstract(p)           => Abstract(p waitFor d) }
              .is { case Constructor(ft)       => Constructor(F.awaitPosFst(self)(d |*| ft)) }
              .is { case Mismatch(ft |*| fu)   => Mismatch(F.awaitPosFst(self)(d |*| ft) |*| fu) }
              .is { case ForbiddenSelfRef(lbl) => ForbiddenSelfRef(lbl waitFor d) }
              .end
          }
        }
      }
  }

  private given Junction.Positive[Outlet] =
    Junction.Positive.from(Outlet.awaitPosFst)
}
