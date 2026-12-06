package duraflow.generic.vis

import duraflow.generic.lang
import duraflow.generic.lang.{++, *}

sealed trait OpTag[Op <: AnyKind]

object OpTag {
  case object Pair extends OpTag[**]
  case object Sum extends OpTag[++]
  case object Enum extends OpTag[lang.Enum]

  def apply[Op <: AnyKind](using op: OpTag[Op]): OpTag[Op] =
    op

  given OpTag[++] = Sum
  given OpTag[**] = Pair
  given OpTag[lang.Enum] = Enum
}
