package libretto.typology.kinds

import scala.annotation.publicInBinary
import scala.quoted.{Expr, Quotes, Type, quotes}

/** Witnesses that `T` is a type constructor taking types of kinds `K` and producing a type of kind `L`∘
 *
 * Note: `K` = [[○]] means `T` is a mono-type (not taking type parameters).
 * Note: `L` can currently be only [[●]]. Higher-order type constructors, such as `[A] =>> [B] =>> C` are subject to future improvements.
 *
 * Examples:
 *
 * ```
 * KindSignature[Int, ○, ●]
 * KindSignature[List, ●, ●]
 * KindSignature[Map, ● × ●, ●]
 * ```
 *
 * Multiple type parameters are represented as a left-nested product,
 * e.g. `KindSignature[[A, B, C] =>> (A, B, C), ● × ● × ●, ●]`, where `● × ● × ●` = `(● × ●) × ●`.
 *
 * Variance of type parameters is ignored (a covariant or contravariant type constructor
 * can always be used as an invariant one).
 *
 * An instance is derived by the [[KindSignature.derive]] macro (or the given [[KindSignature.derived]]),
 * which reports a compile-time error for type constructors whose kind is not representable, namely those
 *  - having a higher-kinded type parameter (e.g. `[F[_]] =>> F[Int]`);
 *  - producing a type constructor (e.g. `[A] =>> [B] =>> (A, B)`);
 *  - having a bounded type parameter (e.g. `[A <: AnyVal] =>> List[A]`).
 */
class KindSignature[T <: AnyKind, K, L] @publicInBinary private[KindSignature] ( // qualified private to work around a crash in Scala 3.7 (ExpandPrivate) when accessed from macro-generated code
  val inKinds: Kinds[K],
  val outKind: Kind[L],
) {
  override def toString: String =
    s"KindSignature($inKinds, $outKind)"
}

object KindSignature {

  /** Derives the kind signature of `T`, inferring the kinds `K`, `L`. */
  transparent inline def derive[T <: AnyKind]: KindSignature[T, ?, ?] =
    ${ deriveImpl[T] }

  /** Derives the kind signature of `T` and checks that it is the expected one, `KindSignature[T, K, L]`.
   *
   * Note: The given instance cannot be [[derive]] itself, because implicit search does not consider
   * a (transparent inline) given whose declared type `KindSignature[T, ?, ?]` does not conform to the
   * expected type `KindSignature[T, K, L]`.
   */
  inline given derived[T <: AnyKind, K, L]: KindSignature[T, K, L] =
    ${ derivedImpl[T, K, L] }

  private def deriveImpl[T <: AnyKind](using Quotes, Type[T]): Expr[KindSignature[T, ?, ?]] =
    val arity = KindAnalyzer().arity[T]
    kindsExpr(arity) match
      case '{ $ks: Kinds[k] } =>
        '{ new KindSignature[T, k, ●]($ks, Kind.Type) }

  private def derivedImpl[T <: AnyKind, K, L](using Quotes, Type[T], Type[K], Type[L]): Expr[KindSignature[T, K, L]] =
    import quotes.reflect.*
    deriveImpl[T] match
      case '{ $ks: KindSignature[T, k, l] } =>
        if TypeRepr.of[k] =:= TypeRepr.of[K] && TypeRepr.of[l] =:= TypeRepr.of[L] then
          ks.asExprOf[KindSignature[T, K, L]]
        else
          def show[X <: AnyKind](using Type[X]): String = TypeRepr.of[X].show(using Printer.TypeReprShortCode)
          report.errorAndAbort(
            s"Kind signature of ${show[T]} is KindSignature[${show[T]}, ${show[k]}, ${show[l]}], " +
            s"which is incompatible with the required KindSignature[${show[T]}, ${show[K]}, ${show[L]}]."
          )

  /** Kinds of `n` proper types, i.e. `○` for `n = 0`, `●` for `n = 1`, and `(● × ●) × ...` for `n > 1`. */
  private def kindsExpr(n: Int)(using Quotes): Expr[Kinds[?]] =
    if n <= 0 then
      '{ Kinds.Empty: Kinds[○] }
    else
      kindNExpr(n) match
        case '{ $k: KindN[k] } => '{ Kinds.NonEmpty[k]($k) }

  /** Left-nested product of `n >= 1` kinds `●`. */
  private def kindNExpr(n: Int)(using Quotes): Expr[KindN[?]] =
    if n <= 1 then
      '{ KindN.Type: KindN[●] }
    else
      kindNExpr(n - 1) match
        case '{ $k: KindN[k] } => '{ KindN.Prod[k, ●]($k, KindN.Type) }

  private class KindAnalyzer(using val q: Quotes) {
    import q.reflect.*

    private enum Shape:
      case Proper
      case Arrow(params: List[(String, TypeBounds)], result: Shape)

    /** Returns the number of type parameters of `T`,
     *  or reports a compile-time error if the kind of `T` is not representable.
     */
    def arity[T <: AnyKind](using Type[T]): Int =
      val t = TypeRepr.of[T]
      shapeOf(t) match
        case Shape.Proper =>
          0
        case Shape.Arrow(params, result) =>
          params.foreach(checkParam(t, _, _))
          result match
            case Shape.Proper =>
              params.size
            case Shape.Arrow(_, _) =>
              fail(t, "It is a higher-order type constructor (i.e. its result is again a type constructor), which is not supported (yet).")

    private def checkParam(t: TypeRepr, name: String, bounds: TypeBounds): Unit =
      val TypeBounds(lo, hi) = bounds
      shapeOf(hi) match
        case Shape.Arrow(_, _) =>
          fail(t, s"Its type parameter $name is higher-kinded, which is not supported (yet).")
        case Shape.Proper =>
          val lower = Option.when(!(lo =:= TypeRepr.of[Nothing]))(s">: ${show(lo)}")
          val upper = Option.when(!(hi =:= TypeRepr.of[Any]))(s"<: ${show(hi)}")
          if lower.isDefined || upper.isDefined then
            val bnds = (lower.toList ++ upper.toList).mkString(" ")
            fail(t, s"Its type parameter $name is bounded ($name $bnds), which is not supported.")

    private def fail(t: TypeRepr, reason: String): Nothing =
      report.errorAndAbort(s"Cannot derive KindSignature for ${show(t)}. $reason")

    private def show(t: TypeRepr): String =
      t.show(using Printer.TypeReprShortCode)

    private def shapeOf(t: TypeRepr): Shape =
      t match
        case tl: TypeLambda =>
          val TypeLambda(names, bounds, body) = tl
          Shape.Arrow(names zip bounds, shapeOf(body))
        case TypeBounds(_, hi) =>
          shapeOf(hi)
        case AppliedType(f, args) =>
          shapeOf(f) match
            case Shape.Arrow(params, result) if params.size == args.size =>
              result
            case _ =>
              report.errorAndAbort(s"Unexpected type application: ${show(t)}")
        case AnnotatedType(u, _) =>
          shapeOf(u)
        case AndType(l, _) =>
          shapeOf(l)
        case OrType(l, _) =>
          shapeOf(l)
        case MatchType(bound, _, _) =>
          shapeOf(bound)
        case p: ParamRef =>
          p.binder match
            case tl: TypeLambda => shapeOf(tl.paramBounds(p.paramNum))
            case _ => Shape.Proper // binder is a method type, i.e. `p` refers to a term parameter
        case tr: TypeRef =>
          val sym = tr.typeSymbol
          if sym.isClassDef then
            sym.declaredTypes.filter(_.isTypeParam) match
              case Nil =>
                Shape.Proper
              case tparams =>
                Shape.Arrow(
                  tparams.map { p =>
                    sym.typeRef.memberType(p) match
                      case b: TypeBounds => (p.name, b)
                      case other => (p.name, TypeBounds(other, other))
                  },
                  Shape.Proper,
                )
          else
            val d = tr.dealias
            if d != tr then
              // type alias (incl. opaque type alias)
              shapeOf(d)
            else
              // abstract type, determine the kind from its upper bound
              val s = tr.translucentSuperType
              if s != tr then shapeOf(s) else Shape.Proper
        case _ =>
          Shape.Proper
  }
}
