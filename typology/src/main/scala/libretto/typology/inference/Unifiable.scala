package libretto.typology.inference

import libretto.scaletto.StarterKit.*

/**
  * @tparam F Type of (concrete) data constructors represented as a Libretto type.
  *    Its type parameter marks spots for nested instances (i.e. it is used to tie the recursive knot).
  *    Example: `type F[X] = OneOf["Pair" :: (X |*| X) || "Either" :: (X |*| X)]`
  *  @tparam T Plain Scala type into which final result is written once propagation settles.
  */
trait Unifiable[F[_], T] {
  def map[A, B]: Sub[A, B] -⚬ (F[A] =⚬ F[B])

  def mapWith[X, A, B](using
    CloseableCosemigroup[X],
  ): Sub[X |*| A, B] -⚬ ((X |*| F[A]) =⚬ F[B])

  def merge[A]: Sub[A |*| A, A] -⚬ ((F[A] |*| F[A]) =⚬ ((F[A] |*| F[A]) |+| F[A])) // left means a mismatch

  def split[A]: Sub[A, A |*| A] -⚬ (F[A] =⚬ (F[A] |*| F[A]))

  def output[A]: Sub[A, Val[T]] -⚬ (F[A] =⚬ Val[T])

  def close[A]: Sub[A, Done] -⚬ (F[A] =⚬ Done)

  def awaitPosFst[A]: Sub[Done |*| A, A] -⚬ ((Done |*| F[A]) =⚬ F[A])
}