package libretto.typology.toylang.typeinfer

import libretto.lambda.{Extractor, MappedMorphism, MonoidalObjectMap, SymmetricMonoidalCategory, UnhandledCase}
import libretto.lambda.util.{SourcePos, TypeEq}
import libretto.lambda.util.TypeEq.Refl
import libretto.lambda.util.unapply.Unapply
import libretto.scaletto.StarterKit.*
import libretto.scaletto.StarterKit.dsl.{|| as |}
import libretto.typology.inference.Unifiable
import libretto.typology.kinds.{Kinds, KindN, ×, ○, ●}
import libretto.typology.toylang.terms.TypedFun
import libretto.typology.toylang.types
import libretto.typology.toylang.types.{Label, Type, TypeConstructor, TypeTag}
import libretto.typology.types.{Routing, TypeExpr, TypeFun}

private[typeinfer] type KindMismatch[Types] = Types |*| Types

private[typeinfer] type TypesF[T, X] = OneOf
  [ "singleType" :: T
  | "prod" :: (X |*| X)
  | "kindMismatch" :: KindMismatch[X]
  ]

private[typeinfer] type Types[T] = Rec[TypesF[T, _]]

private[typeinfer] object Types {
  def SingleType[T]: Extractor[-⚬, |*|, Types[T],T] =
    OneOf.partition[TypesF[T, Types[T]]]["singleType"].afterUnpack

  def Prod[T]: Extractor[-⚬, |*|, Types[T], Types[T] |*| Types[T]] =
    OneOf.partition[TypesF[T, Types[T]]]["prod"].afterUnpack

  def KindMismatch[T]: Extractor[-⚬, |*|, Types[T], KindMismatch[Types[T]]] =
    OneOf.partition[TypesF[T, Types[T]]]["kindMismatch"].afterUnpack

  def map[T, U]: Sub[T, U] -⚬ (Types[T] =⚬ Types[U]) =
    λ { case *(f) =>
      λ.closure.rec { self =>
        switch(_)
          .is { case KindMismatch(x |*| y) => KindMismatch(self(x) |*| self(y)) }
          .is { case SingleType(t) => SingleType(f(t)) }
          .is { case Prod(ts1 |*| ts2) => Prod(self(ts1) |*| self(ts2)) }
          .end
      }
    }

  def splitMap[T, U, V]: Sub[T, U |*| V] -⚬ (Types[T] =⚬ (Types[U] |*| Types[V])) =
    λ { case *(f) =>
      λ.closure.rec { self => ts =>
        switch(ts)
          .is { case KindMismatch(mismatch) =>
            val x |*| y = mismatch
            val xu |*| xv = self(x)
            val yu |*| yv = self(y)
            KindMismatch(xu |*| yu) |*| KindMismatch(xv |*| yv)
          }
          .is { case SingleType(t) =>
            val u |*| v = f(t)
            SingleType(u) |*| SingleType(v)
          }
          .is { case Prod(ts1 |*| ts2) =>
            val (u1 |*| v1) = self(ts1)
            val (u2 |*| v2) = self(ts2)
            Prod(u1 |*| u2) |*| Prod(v1 |*| v2)
          }
          .end
      }
    }

  def mapWith[X, T, U](using Cosemigroup[X]): Sub[X |*| T, U] -⚬ ((X |*| Types[T]) =⚬ Types[U]) =
    λ { case *(f) =>
      λ.closure.rec { self =>
        { case +(x) |*| ts =>
          switch(ts)
            .is { case KindMismatch(p |*| q) => KindMismatch(self(x |*| p) |*| self(x |*| q)) }
            .is { case SingleType(t) => SingleType(f(x |*| t)) }
            .is { case Prod(ts1 |*| ts2) => Prod(self(x |*| ts1) |*| self(x |*| ts2)) }
            .end
        }
      }
    }

  def merge[T]: Sub[T |*| T, T] -⚬ ((Types[T] |*| Types[T]) =⚬ Types[T]) =
    λ { case *(f) =>
      λ.closure.rec { self =>
        { case ts |*| us =>
          switch(ts |*| us)
            .is { case SingleType(t) |*| SingleType(u) => SingleType(f(t |*| u)) }
            .is { case Prod(t1 |*| t2) |*| Prod(u1 |*| u2) => Prod(self(t1 |*| u1) |*| self(t2 |*| u2)) }
            .is { case ts |*| us => KindMismatch(ts |*| us) }
            .end
        }
      }
    }

  def output[V, T]: (
    /* outputElem: */ Sub[T, Val[Type[V]]]
  ) -⚬ (Types[T] =⚬ Val[types.Types[V]]) =
    λ { case *(outputElem) =>
      λ.closure.rec { self =>
        { ts =>
          switch(ts)
            .is { case SingleType(t) =>
              outputElem(t) |> mapVal { types.Types.SingleType(_) }
            }
            .is { case Prod(ts |*| us) =>
              (self(ts) ** self(us)) |> mapVal { case (ts, us) => types.Types.Product(ts, us) }
            }
            .is { case KindMismatch(x |*| y) =>
              (self(x) ** self(y)) |> mapVal { case (x, y) => types.Types.KindMismatch(x, y) }
            }
            .end
        }
      }
    }

  def close[T]: (
    /* closeElem: */ Sub[T, Done]
  ) -⚬ (Types[T] =⚬ Done) =
    λ { case *(closeElem) =>
      λ.closure.rec { self =>
        { ts =>
          switch(ts)
            .is { case SingleType(t) => closeElem(t) }
            .is { case Prod(t |*| u) => join(self(t) |*| self(u)) }
            .is { case KindMismatch(x |*| y) => join(self(x) |*| self(y)) }
            .end
        }
      }
    }
}

private[typeinfer] type FixOrPFix[T] = OneOf
  [ "fix" :: Val[TypeConstructor.Fix[Nothing, ?]]

  // Parameterized fixed point.
  // The nesting of the types must correspond to the kinds of PFix type parameters.
  // Once Libretto has existentials, can use them to ensure well-kindedness statically.
  | "pfix" :: (Val[TypeConstructor.PFix[Nothing, ?, ?]] |*| Types[T])
  ]

private[typeinfer] type NonAbstractType[T] = OneOf
  [ "unit" ::  Done
  | "int" :: Done
  | "string" :: Done
  | "recType" :: FixOrPFix[T]
  | "recCall" :: (T |*| T)
  | "either" :: (T |*| T)
  | "pair" :: (T |*| T)
  ]

private[typeinfer] object NonAbstractType {
  type Mismatch[T] = NonAbstractType[T] |*| NonAbstractType[T]

  private def inject[V, T](using
    u: Unapply[NonAbstractType[T], OneOf],
  )(
    label: String,
  )(using
    i: OneOf.IsCaseOf[label.type, u.A]
  ): i.Type -⚬ NonAbstractType[T] =
    OneOf
      .inject(label)
      .to(using u.ev.flip)

  private def partition[T](using
    u: Unapply[NonAbstractType[T], OneOf],
    cs: OneOf.CaseList[u.A],
  ): OneOf.Partitioning[u.A] =
    OneOf.partition[NonAbstractType[T]]

  def Pair[T]: Extractor[-⚬, |*|, NonAbstractType[T], T |*| T] =
    partition[T]["pair"]

  def Either[T]: Extractor[-⚬, |*|, NonAbstractType[T], T |*| T] =
    partition[T]["either"]

  def RecCall[T]: Extractor[-⚬, |*|, NonAbstractType[T], T |*| T] =
    partition[T]["recCall"]

  def fix[T]: Val[TypeConstructor.Fix[Nothing, ?]] -⚬ NonAbstractType[T] =
    RecType.reinject ∘ Fix.reinject

  def pfixs[T]: (Val[TypeConstructor.PFix[Nothing, ?, ?]] |*| Types[T]) -⚬ NonAbstractType[T] =
    RecType.reinject ∘ PFix.reinject

  def pfix[T]: (Val[TypeConstructor.PFix[Nothing, ●, ?]] |*| T) -⚬ NonAbstractType[T] =
    pfixs ∘ par(mapVal(p => p), Types.SingleType[T].reinject)

  def RecType[T]: Extractor[-⚬, |*|, NonAbstractType[T], FixOrPFix[T]] =
    partition[T]["recType"]

  def Fix[T]: Extractor[-⚬, |*|, FixOrPFix[T], Val[TypeConstructor.Fix[Nothing, ?]]] =
    OneOf.partition[FixOrPFix[T]]["fix"]

  def PFix[T]: Extractor[-⚬, |*|, FixOrPFix[T], Val[TypeConstructor.PFix[Nothing, ?, ?]] |*| Types[T]] =
    OneOf.partition[FixOrPFix[T]]["pfix"]

  def String[T]: Extractor[-⚬, |*|, NonAbstractType[T], Done] =
    partition[T]["string"]

  def Int[T]: Extractor[-⚬, |*|, NonAbstractType[T], Done] =
    partition[T]["int"]

  def Unit[T]: Extractor[-⚬, |*|, NonAbstractType[T], Done] =
    partition[T]["unit"]

  def lift[T](
    t: Type[Nothing],
  )(
    inject: NonAbstractType[T] -⚬ T,
  ): One -⚬ T = {
    import libretto.typology.toylang.types.{TypeConstructor as TC}

    val ct = new CompilationTarget[T](inject)
    import ct.{Map_○, Map_●}

    t.compile[-⚬, |*|, One, ct.as, One](
      Map_○,
      ct.compilePrimitive,
    )(using dsl.category)
      .get(Map_○, Map_●)
  }

  def isPair[T]: NonAbstractType[T] -⚬ (NonAbstractType[T] |+| (T |*| T)) =
    λ { t =>
      switch(t)
        .is { case Pair(r |*| s) => injectR(r |*| s) }
        .is { case other         => injectL(other) }
        .end
    }

  def isRecCall[T]: NonAbstractType[T] -⚬ (NonAbstractType[T] |+| (T |*| T)) =
    λ { t =>
      switch(t)
        .is { case RecCall(r |*| s) => injectR(r |*| s) }
        .is { case other            => injectL(other) }
        .end
    }

  def map[T, U]: Sub[T, U] -⚬ (NonAbstractType[T] =⚬ NonAbstractType[U]) =
    λ { case *(g) =>
      λ.closure.rec { self =>
        switch(_)
          .is { case Pair(r |*| s) => Pair(g(r) |*| g(s)) }
          .is { case Either(r |*| s) => Either(g(r) |*| g(s)) }
          .is { case RecCall(r |*| s) => RecCall(g(r) |*| g(s)) }
          .is { case RecType(Fix(f)) => fix(f) }
          .is { case RecType(PFix(f |*| x)) => pfixs(f |*| Types.map(g)(x)) }
          .is { case String(d) => String(d) }
          .is { case Int(d) => Int(d) }
          .is { case Unit(d) => Unit(d) }
          .end
      }
    }

  def mapWith[X, A, B](using
    X: CloseableCosemigroup[X],
  ): Sub[X |*| A, B] -⚬ ((X |*| NonAbstractType[A]) =⚬ NonAbstractType[B]) =
    λ { case *(g) =>
      λ.closure.rec { self =>
        { case +(x) |*| t =>
          switch(t)
            .is { case Pair(r |*| s) => Pair(g(x |*| r) |*| g(x |*| s)) }
            .is { case Either(r |*| s) => Either(g(x |*| r) |*| g(x |*| s)) }
            .is { case RecCall(r |*| s) => RecCall(g(x |*| r) |*| g(x |*| s)) }
            .is { case RecType(Fix(f)) => fix(f waitFor X.close(x)) }
            .is { case RecType(PFix(f |*| ts)) => pfixs(f |*| Types.mapWith(g)(x |*| ts)) }
            .is { case String(d) => String(d waitFor X.close(x)) }
            .is { case Int(d) => Int(d waitFor X.close(x)) }
            .is { case Unit(d) => Unit(d waitFor X.close(x)) }
            .end
        }
      }
    }

  def splitMap[T, Y, Z]: (
    Sub[T, Y |*| Z],
  ) -⚬ (NonAbstractType[T] =⚬ (NonAbstractType[Y] |*| NonAbstractType[Z])) =
    λ { case *(f) => λ.closure.rec { self => t =>
      switch(t)
        .is { case Pair(r |*| s) =>
          val r1 |*| r2 = f(r)
          val s1 |*| s2 = f(s)
          Pair(r1 |*| s1) |*| Pair(r2 |*| s2)
        }
        .is { case Either(r |*| s) =>
          val r1 |*| r2 = f(r)
          val s1 |*| s2 = f(s)
          Either(r1 |*| s1) |*| Either(r2 |*| s2)
        }
        .is { case RecCall(r |*| s) =>
          val r1 |*| r2 = f(r)
          val s1 |*| s2 = f(s)
          RecCall(r1 |*| s1) |*| RecCall(r2 |*| s2)
        }
        .is { case RecType(Fix(+(g))) => fix(g) |*| fix(g) }
        .is { case RecType(PFix(+(g) |*| t)) =>
          val t1 |*| t2 = Types.splitMap(f)(t)
          pfixs(g |*| t1) |*| pfixs(g |*| t2)
        }
        .is { case String(+(t)) => String(t) |*| String(t) }
        .is { case Int(+(t)) => Int(t) |*| Int(t) }
        .is { case Unit(+(t)) => Unit(t) |*| Unit(t) }
        .end
    }}

  def split[T]: (
    Sub[T, T |*| T],
  ) -⚬ (NonAbstractType[T] =⚬ (NonAbstractType[T] |*| NonAbstractType[T])) =
    splitMap[T, T, T]

  def merge[V, T]: (
    Sub[T |*| T, T],
  ) -⚬ ((NonAbstractType[T] |*| NonAbstractType[T]) =⚬ (Mismatch[T] |+| NonAbstractType[T])) =
    λ { case *(g) => λ.closure { case a |*| b =>
      switch(a |*| b)
        .is { case Pair(a1 |*| a2) |*| Pair(b1 |*| b2) => Pair(g(a1 |*| b1) |*| g(a2 |*| b2)) |> injectR }
        .is { case Either(p |*| q) |*| Either(r |*| s) => Either(g(p |*| r) |*| g(q |*| s)) |> injectR }
        .is { case RecCall(p |*| q) |*| RecCall(r |*| s) => RecCall(g(p |*| r) |*| g(q |*| s)) |> injectR }
        .is { case RecType(Fix(f)) |*| RecType(Fix(g)) =>
          val fg =
            (f ** g) |> mapVal { case (f, g) =>
              if (f == g) Left(f)
              else        Right((f, g))
            } |> liftEither
          switch(fg)
            .is { case InL(f)  => fix(f) |> injectR }
            .is { case InR(fg) => injectL(fg |> liftPair > par(fix, fix)) }
            .end
        }
        .is { case RecType(PFix(f |*| x)) |*| RecType(PFix(h |*| y)) =>
          val fh =
            (f ** h) |> mapVal { case (f, h) =>
              if (f == h) Left(f)
              else        Right((f, h))
            } |> liftEither
          switch(fh)
            .is { case InL(f)  => pfixs(f |*| Types.merge(g)(x |*| y)) |> injectR }
            .is { case InR(fh) => (fh |*| x |*| y) |> crashNow(s"TODO type mismatch (at ${summon[SourcePos]})") }
            .end
        }
        .is { case String(x) |*| String(y) => String(join(x |*| y)) |> injectR }
        .is { case Int(x) |*| Int(y) => Int(join(x |*| y)) |> injectR }
        .is { case Unit(x) |*| Unit(y) => Unit(join(x |*| y)) |> injectR }
        .is { case a |*| b => injectL(a |*| b) }
        .end
    }}

  def output[V, T]: (
    /* outputElem: */ Sub[T, Val[Type[V]]] |*|
    /* selfRef:    */ Sub[Val[V], Val[Type[V]]]
  ) -⚬ (NonAbstractType[T] =⚬ Val[Type[V]]) =
    λ { case *(outputElem) |*| *(selfRef) =>
      λ.closure.rec { self =>
        { x =>
          switch(x)
            .is { case Pair(x1 |*| x2) =>
              (outputElem(x1) ** outputElem(x2)) |> mapVal { case (t1, t2) =>
                Type.pair(t1, t2)
              }
            }
            .is { case Either(a |*| b) =>
              (outputElem(a) ** outputElem(b)) |> mapVal { case (a, b) =>
                Type.pair(a, b)
              }
            }
            .is { case RecCall(a |*| b) =>
              (outputElem(a) ** outputElem(b)) |> mapVal { case (a, b) =>
                Type.recCall(a, b)
              }
            }
            .is { case RecType(Fix(f)) =>
              f |> mapVal { f => Type.fix(f.vmap(identity)) }
            }
            .is { case RecType(PFix(pf |*| p)) =>
              (pf ** Types.output(outputElem)(p)) |> mapVal { case (pf, p) =>
                Type.Fun.pfixUnsafe(pf.vmap(identity), p)
              }
            }
            .is { case String(x) => x |> constVal(Type.string) }
            .is { case Int(x) => x |> constVal(Type.int) }
            .is { case Unit(x) => x |> constVal(Type.unit) }
            .end
        }
      }
    }

  def close[V, T]: (
    /* closeElem: */ Sub[T, Done] |*|
    /* closeVar: */  Sub[Val[V], Done]
  ) -⚬ (NonAbstractType[T] =⚬ Done) =
    λ { case *(closeElem) |*| *(closeVar) =>
      λ.closure.rec { self =>
        { t =>
          switch(t)
            .is { case Pair(a |*| b) => join(closeElem(a) |*| closeElem(b)) }
            .is { case Either(a |*| b) => join(closeElem(a) |*| closeElem(b)) }
            .is { case RecCall(a |*| b) => join(closeElem(a) |*| closeElem(b)) }
            .is { case RecType(Fix(f)) => neglect(f) }
            .is { case RecType(PFix(f |*| x)) => join(neglect(f) |*| Types.close(closeElem)(x)) }
            .is { case String(x) => x }
            .is { case Int(x) => x }
            .is { case Unit(x) => x }
            .end
        }
      }
    }

  def awaitPosFst[V, T]: (
    Sub[Done |*| T, T] |*|
    Sub[Done |*| Val[V], Val[V]]
  ) -⚬ ((Done |*| NonAbstractType[T]) =⚬ NonAbstractType[T]) =
    λ { case *(g) |*| *(h) =>
      λ.closure.rec { self =>
        { case d |*| t =>
          switch(t)
            .is { case Pair(a |*| b) => Pair(g(d |*| a) |*| b) }
            .is { case Either(a |*| b) => Either(g(d |*| a) |*| b) }
            .is { case RecCall(a |*| b) => RecCall(g(d |*| a) |*| b) }
            .is { case RecType(Fix(f)) => fix(f waitFor d) }
            .is { case RecType(PFix(f |*| x)) => pfixs(f.waitFor(d) |*| x) }
            .is { case String(x) => String(join(d |*| x)) }
            .is { case Int(x) => Int(join(d |*| x)) }
            .is { case Unit(x) => Unit(join(d |*| x)) }
            .end
        }
      }
    }

  private class CompilationTarget[T](
    lift: NonAbstractType[T] -⚬ T,
  ) {
    def toTypes[P, Q](pq: P as Q)(using p: KindN[P]): Q -⚬ Types[T] =
      pq match
        case Map_○ =>
          KindN.cannotBeUnit(p)
        case Map_● =>
          Types.SingleType[T].reinject
        case π: Pair[p1, p2, q1, q2] =>
          val (p1, p2) = KindN.unpair(p: KindN[p1 × p2])
          par(
            toTypes(π.f1)(using p1),
            toTypes(π.f2)(using p2),
          ) > Types.Prod.reinject

    def compilePFix[P, Q, X](
      pq: P as Q,
      f: TypeConstructor.PFix[Nothing, P, X],
    )(using
      KindN[P],
    ): Q -⚬ T =
      λ { q =>
        (constantVal(f) |*| toTypes(pq)(q)) |> NonAbstractType.pfixs > lift
      }

    def doCompilePrimitive[k, l, q](
      fk: k as q,
      x: TypeConstructor[Nothing, k, l],
    ): MappedMorphism[-⚬, as, k, l] = {
      import TypeConstructor.{Pair as _, *}
      x match {
        case UnitType() =>
          MappedMorphism(Map_○, done > Unit.reinject > lift, Map_●)
        case IntType() =>
          MappedMorphism(Map_○, done > Int.reinject > lift, Map_●)
        case StringType() =>
          MappedMorphism(Map_○, done > String.reinject > lift, Map_●)
        case TypeConstructor.Pair() =>
          MappedMorphism(Pair(Map_●, Map_●), NonAbstractType.Pair.reinject > lift, Map_●)
        case Sum() =>
          MappedMorphism(Pair(Map_●, Map_●), Either.reinject > lift, Map_●)
        case TypeConstructor.RecCall() =>
          MappedMorphism(Pair(Map_●, Map_●), NonAbstractType.RecCall.reinject > lift, Map_●)
        case f @ TypeConstructor.Fix(_, _) =>
          MappedMorphism(Map_○, const(f) > NonAbstractType.fix > lift, Map_●)
        case p @ TypeConstructor.PFix(_, _) =>
          import p.g.inKind1
          MappedMorphism(fk, compilePFix(fk, p), Map_●)
        case AbstractType(nothing) =>
          MappedMorphism(Map_○, nothing, Map_●)
        case TypeConstructor.TypeMismatch(a, b) =>
          UnhandledCase.raise(s"TypeMismatch($a, $b)")
        case TypeConstructor.ForbiddenSelfRef(v) =>
          UnhandledCase.raise(s"ForbiddenSelfReference($v)")
      }
    }

    val compilePrimitive: [k, l, q] => (
      k as q,
      TypeConstructor[Nothing, k, l],
    ) => MappedMorphism[-⚬, as, k, l] =
      [k, l, q] => (
        fk: k as q,
        x: TypeConstructor[Nothing, k, l],
      ) =>
        doCompilePrimitive[k, l, q](fk, x)

    infix sealed trait as[K, Q]

    case object Map_○ extends as[○, One]
    case object Map_● extends as[●, T]
    case class Pair[K1, K2, Q1, Q2](
      f1: K1 as Q1,
      f2: K2 as Q2,
    ) extends as[K1 × K2, Q1 |*| Q2]

    def split[K, Q](splitT: T -⚬ (T |*| T))(
      kq: K as Q,
    ): Q -⚬ (Q |*| Q) =
      kq match {
        case Map_● =>
          splitT
        case other =>
          UnhandledCase.raise(s"split($other)")
      }

    given objectMap: MonoidalObjectMap[as, ×, ○, |*|, One] =
      new MonoidalObjectMap[as, ×, ○, |*|, One] {

        override def uniqueOutputType[A, B, C](f: as[A, B], g: as[A, C]): B =:= C =
          (f, g) match {
            case (Map_○, Map_○) => summon[B =:= C]
            case (Map_●, Map_●) => summon[B =:= C]
            case (Pair(f1, f2), Pair(g1, g2)) =>
              (uniqueOutputType(f1, g1), uniqueOutputType(f2, g2)) match {
                case (TypeEq(Refl()), TypeEq(Refl())) =>
                  summon[B =:= C]
              }
          }

        override def pair[A1, A2, X1, X2](f1: as[A1, X1], f2: as[A2, X2]): as[A1 × A2, X1 |*| X2] =
          Pair(f1, f2)

        override def unpair[A1, A2, X](f: as[A1 × A2, X]): Unpaired[A1, A2, X] =
          f match {
            case Pair(f1, f2) => Unpaired.Impl(f1, f2)
          }

        override def unit: as[○, One] =
          Map_○
      }
  }

  given Unifiable[NonAbstractType, Type[Label]] with {
    override def map[A, B]: Sub[A, B] -⚬ (NonAbstractType[A] =⚬ NonAbstractType[B]) =
      NonAbstractType.map

    override def mapWith[X, A, B](using CloseableCosemigroup[X]): (
      Sub[X |*| A, B]
    ) -⚬ ((X |*| NonAbstractType[A]) =⚬ NonAbstractType[B]) =
      NonAbstractType.mapWith

    override def merge[A]: (
      Sub[A |*| A, A]
    ) -⚬ ((NonAbstractType[A] |*| NonAbstractType[A]) =⚬ (Mismatch[A] |+| NonAbstractType[A])) =
      NonAbstractType.merge

    override def split[A]: (
      Sub[A, A |*| A]
    ) -⚬ (NonAbstractType[A] =⚬ (NonAbstractType[A] |*| NonAbstractType[A])) =
      NonAbstractType.split

    override def output[A]: Sub[A, Val[Type[Label]]] -⚬ (NonAbstractType[A] =⚬ Val[Type[Label]]) =
      introSnd(sub(mapVal(Type.forbiddenSelfReference[Label](_)))) >
      NonAbstractType.output

    override def close[A]: Sub[A, Done] -⚬ (NonAbstractType[A] =⚬ Done) =
      introSnd(sub(neglect)) >
      NonAbstractType.close


    override def awaitPosFst[A]: Sub[Done |*| A, A] -⚬ ((Done |*| NonAbstractType[A]) =⚬ NonAbstractType[A]) =
      introSnd(sub(summon[Junction.Positive[Val[Label]]].awaitPosFst)) >
      NonAbstractType.awaitPosFst
  }
}
