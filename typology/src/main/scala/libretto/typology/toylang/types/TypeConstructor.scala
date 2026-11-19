package libretto.typology.toylang.types

import libretto.lambda.{MappedMorphism,  MonoidalObjectMap, UnhandledCase}
import libretto.typology.kinds.*
import libretto.typology.types.{Multiplier, OpenTypeExpr, TypeExpr}

/** Represents toylang's native type constructors.
  *
  * @tparam TC type of type constructors in nested positions.
  *   It will typically contain [[TypeConstructor]] itself, forming recursively defined type constructors.
  * @tparam K input kind
  * @tparam L output kind
  */
sealed trait TypeConstructor[TC[_, _], K, L](using
  val inKind: Kinds[K],
  val outKind: Kind[L],
) {
  import TypeConstructor.*

  def tcmap[TC1[_, _]](f: [x, y] => TC[x, y] => TC1[x, y]): TypeConstructor[TC1, K, L] =
    this match {
      case Fix(g, h)           => Fix(g, h.translate(f))
      case x @ PFix(g, h)      => import x.given; PFix(g, h.translate(f))
      case UnitType()          => UnitType()
      case IntType()           => IntType()
      case StringType()        => StringType()
      case Pair()              => Pair()
      case Sum()               => Sum()
      case RecCall()           => RecCall()
    }
}

object TypeConstructor {
  case class UnitType[TC[_, _]]() extends TypeConstructor[TC, ○, ●]
  case class IntType[TC[_, _]]() extends TypeConstructor[TC, ○, ●]
  case class StringType[TC[_, _]]() extends TypeConstructor[TC, ○, ●]

  case class Pair[TC[_, _]]() extends TypeConstructor[TC, ● × ●, ●]
  case class Sum[TC[_, _]]() extends TypeConstructor[TC, ● × ●, ●]
  case class RecCall[TC[_, _]]() extends TypeConstructor[TC, ● × ●, ●]

  case class Fix[TC[_, _], K](
    m: Multiplier[×, ●, K],
    g: OpenTypeExpr[TC, K, ●],
  ) extends TypeConstructor[TC, ○, ●] {
    override def tcmap[TC1[_, _]](f: [x, y] => TC[x, y] => TC1[x, y]): Fix[TC1, K] =
      Fix(m, g.translate(f))
  }

  case class PFix[TC[_, _], P, X](
    m: Multiplier[×, ●, X],
    g: OpenTypeExpr.LTrimmed[TC, P, X, ●],
  ) extends TypeConstructor[TC, P, ●](using Kinds(g.inKind1)) {
    override def tcmap[TC1[_, _]](f: [x, y] => TC[x, y] => TC1[x, y]): PFix[TC1, P, X] =
      PFix(m, g.translate(f))
  }

  case class Pure[K, L](value: TypeConstructor[Pure, K, L]) {
    def embed[TC[_, _]](f: [k, l] => TypeConstructor[TC, k, l] => TC[k, l]): TC[K, L] =
      f(value.tcmap[TC]([x, y] => (p: Pure[x, y]) => p.embed(f)))
  }

  object Pure {
    def embed[TC[_, _]](
      f: [k, l] => TypeConstructor[TC, k, l] => TC[k, l],
    ): [K, L] => Pure[K, L] => TC[K, L] =
      [K, L] => (p: Pure[K, L]) => p.embed(f)
  }
}
