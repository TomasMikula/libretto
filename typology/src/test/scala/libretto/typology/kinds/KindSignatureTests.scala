package libretto.typology.kinds

import org.scalatest.funsuite.AnyFunSuite
import scala.compiletime.testing.{typeCheckErrors, typeChecks}

class KindSignatureTests extends AnyFunSuite {

  private def kindsOf[T <: AnyKind, K, L](ks: KindSignature[T, K, L]): Kinds[K] =
    ks.inKinds

  test("KindSignature[Int, ○, ●]") {
    val ks = summon[KindSignature[Int, ○, ●]]
    assert(ks.inKinds == Kinds.Empty)
    assert(ks.outKind == Kind.Type)
  }

  test("KindSignature[List, ●, ●]") {
    val ks = summon[KindSignature[List, ●, ●]]
    assert(ks.inKinds == Kinds(KindN.Type))
    assert(ks.outKind == Kind.Type)
  }

  test("KindSignature[Map, ● × ●, ●]") {
    val ks = summon[KindSignature[Map, ● × ●, ●]]
    assert(ks.inKinds == Kinds(KindN.Type × KindN.Type))
    assert(ks.outKind == Kind.Type)
  }

  test("derive infers the kinds") {
    val ks0 = KindSignature.derive[Int]
    val ks1 = KindSignature.derive[List]
    val ks2 = KindSignature.derive[Map]

    // check the inferred types
    ks0: KindSignature[Int, ○, ●]
    ks1: KindSignature[List, ●, ●]
    ks2: KindSignature[Map, ● × ●, ●]

    assert(ks0.inKinds == Kinds.Empty)
    assert(ks1.inKinds == Kinds(KindN.Type))
    assert(ks2.inKinds == Kinds(KindN.Type × KindN.Type))
  }

  test("mono-types") {
    summon[KindSignature[String, ○, ●]]
    summon[KindSignature[List[Int], ○, ●]]
    summon[KindSignature[Map[String, List[Int]], ○, ●]]
    summon[KindSignature[(Int, String), ○, ●]]
    summon[KindSignature[Int => String, ○, ●]]
    summon[KindSignature[Int | String, ○, ●]]
    summon[KindSignature["foo", ○, ●]]
    summon[KindSignature[Nothing, ○, ●]]
    summon[KindSignature[Any, ○, ●]]
  }

  test("variance is ignored") {
    class Co[+A]
    class Contra[-A]
    class Mixed[-A, +B, C]

    summon[KindSignature[Co, ●, ●]]
    summon[KindSignature[Contra, ●, ●]]
    summon[KindSignature[Mixed, ● × ● × ●, ●]]
    summon[KindSignature[Function1, ● × ●, ●]]
    summon[KindSignature[[A, B] =>> A => B, ● × ●, ●]]
    summon[KindSignature[[A, B] =>> Function1[B, A], ● × ●, ●]]
    summon[KindSignature[[A, B] =>> Function1[A, A] | Function1[B, B], ● × ●, ●]]
  }

  test("more than two type parameters are left-nested") {
    val ks = summon[KindSignature[Tuple3, ● × ● × ●, ●]]
    summon[KindSignature[Tuple3, (● × ●) × ●, ●]]
    assert(ks.inKinds == Kinds((KindN.Type × KindN.Type) × KindN.Type))

    val ks4 = summon[KindSignature[[A, B, C, D] =>> (A, B, C, D), ● × ● × ● × ●, ●]]
    assert(ks4.inKinds == Kinds(((KindN.Type × KindN.Type) × KindN.Type) × KindN.Type))

    assert(!typeChecks("summon[KindSignature[Tuple3, ● × (● × ●), ●]]"))
  }

  test("type lambdas") {
    summon[KindSignature[[A] =>> A, ●, ●]]
    summon[KindSignature[[A] =>> Int, ●, ●]]
    summon[KindSignature[[A] =>> Map[A, Int], ●, ●]]
    summon[KindSignature[[A, B] =>> Map[B, A], ● × ●, ●]]
    summon[KindSignature[[A, B] =>> (A, List[B]), ● × ●, ●]]
    summon[KindSignature[Either[Int, _], ●, ●]]
  }

  test("type aliases") {
    type Id[A] = A
    type IntMap[V] = Map[Int, V]
    type Pair[A, B] = (A, B)
    type IntList = List[Int]
    type L = List

    summon[KindSignature[Id, ●, ●]]
    summon[KindSignature[IntMap, ●, ●]]
    summon[KindSignature[Pair, ● × ●, ●]]
    summon[KindSignature[IntList, ○, ●]]
    summon[KindSignature[L, ●, ●]]
    summon[KindSignature[Option, ●, ●]]
    summon[KindSignature[Seq, ●, ●]]
  }

  test("abstract types") {
    def kindsOfF[F[_]]: Kinds[?] = kindsOf(KindSignature.derive[F])
    def kindsOfG[G[_, _]]: Kinds[?] = kindsOf(KindSignature.derive[G])
    def kindsOfA[A]: Kinds[?] = kindsOf(KindSignature.derive[A])
    def kindsOfFA[F[_], A]: Kinds[?] = kindsOf(KindSignature.derive[F[A]])

    assert(kindsOfF[List] == Kinds(KindN.Type))
    assert(kindsOfG[Map] == Kinds(KindN.Type × KindN.Type))
    assert(kindsOfA[Int] == Kinds.Empty)
    assert(kindsOfFA[List, Int] == Kinds.Empty)

    trait Abstract {
      type F[A]
      type B
    }
    def kindsOfMembers(a: Abstract): (Kinds[?], Kinds[?]) =
      (kindsOf(KindSignature.derive[a.F]), kindsOf(KindSignature.derive[a.B]))

    assert(kindsOfMembers(new Abstract { type F[A] = A; type B = Int }) == (Kinds(KindN.Type), Kinds.Empty))
  }

  test("opaque types") {
    import KindSignatureTests.Opaque.*
    summon[KindSignature[Opaque0, ○, ●]]
    summon[KindSignature[Opaque1, ●, ●]]
    summon[KindSignature[Opaque2, ● × ●, ●]]
  }

  test("wrong kinds are not accepted") {
    assert(!typeChecks("summon[KindSignature[Int, ●, ●]]"))
    assert(!typeChecks("summon[KindSignature[List, ○, ●]]"))
    assert(!typeChecks("summon[KindSignature[List, ● × ●, ●]]"))
    assert(!typeChecks("summon[KindSignature[List, ●, ○]]"))
    assert(!typeChecks("summon[KindSignature[Map, ●, ●]]"))
    assert(!typeChecks("summon[KindSignature[Map, ○, ●]]"))
    assert(!typeChecks("KindSignature.derive[List]: KindSignature[List, ○, ●]"))

    typeCheckErrors("summon[KindSignature[List, ○, ●]]") match
      case List(e) => assert(e.message.contains("incompatible with the required"), e.message)
      case es => fail(s"Expected a single compilation error, got: ${es.map(_.message)}")
  }

  private def assertDeriveFails(errors: List[scala.compiletime.testing.Error], expectedFragments: String*): Unit =
    errors match
      case List(e) =>
        assert(e.message.contains("Cannot derive KindSignature"), e.message)
        expectedFragments.foreach { fragment =>
          assert(e.message.contains(fragment), e.message)
        }
      case Nil =>
        fail("Expected a compilation error, but the code compiled")
      case es =>
        fail(s"Expected a single compilation error, got:\n${es.map(_.message).mkString("\n")}")

  test("higher-kinded type parameter is rejected") {
    trait Functor[F[_]]
    trait Bifunctor[F[_, _]]
    trait Weird[A, F[_]]
    type HK = [F[_]] =>> F[Int]

    assertDeriveFails(typeCheckErrors("KindSignature.derive[Functor]"), "type parameter F is higher-kinded")
    assertDeriveFails(typeCheckErrors("KindSignature.derive[Bifunctor]"), "type parameter F is higher-kinded")
    assertDeriveFails(typeCheckErrors("KindSignature.derive[Weird]"), "type parameter F is higher-kinded")
    assertDeriveFails(typeCheckErrors("KindSignature.derive[[F[_]] =>> F[Int]]"), "type parameter F is higher-kinded")
    assertDeriveFails(typeCheckErrors("KindSignature.derive[[A, G[_[_]]] =>> A]"), "type parameter G is higher-kinded")
    assertDeriveFails(typeCheckErrors("KindSignature.derive[HK]"), "type parameter F is higher-kinded")

    // also via summoning
    assertDeriveFails(typeCheckErrors("summon[KindSignature[Functor, ●, ●]]"), "type parameter F is higher-kinded")
  }

  test("higher-order type constructor (returning a type constructor) is rejected") {
    type Curried = [A] =>> [B] =>> (A, B)

    assertDeriveFails(typeCheckErrors("KindSignature.derive[[A] =>> [B] =>> (A, B)]"), "higher-order")
    assertDeriveFails(typeCheckErrors("KindSignature.derive[[A, B] =>> [C] =>> (A, B, C)]"), "higher-order")
    assertDeriveFails(typeCheckErrors("KindSignature.derive[[A] =>> List]"), "higher-order")
    assertDeriveFails(typeCheckErrors("KindSignature.derive[Curried]"), "higher-order")
    assertDeriveFails(typeCheckErrors("summon[KindSignature[Curried, ●, ●]]"), "higher-order")

    def abstractCurried[F <: [A] =>> [B] =>> Any]: List[scala.compiletime.testing.Error] =
      typeCheckErrors("KindSignature.derive[F]")
    assertDeriveFails(abstractCurried[Curried], "higher-order")
  }

  test("bounded type parameter is rejected") {
    class UpperBounded[A <: AnyVal]
    class LowerBounded[A >: Null]
    class BoundedSecond[A, B <: A]

    assertDeriveFails(typeCheckErrors("KindSignature.derive[UpperBounded]"), "type parameter A is bounded (A <: AnyVal)")
    assertDeriveFails(typeCheckErrors("KindSignature.derive[LowerBounded]"), "type parameter A is bounded (A >: Null)")
    assertDeriveFails(typeCheckErrors("KindSignature.derive[BoundedSecond]"), "type parameter B is bounded")
    assertDeriveFails(typeCheckErrors("KindSignature.derive[[A <: String] =>> List[A]]"), "type parameter A is bounded")
    assertDeriveFails(typeCheckErrors("KindSignature.derive[[A >: Int] =>> List[A]]"), "type parameter A is bounded")
    assertDeriveFails(typeCheckErrors("KindSignature.derive[Enum]"), "type parameter E is bounded")
    assertDeriveFails(typeCheckErrors("summon[KindSignature[UpperBounded, ●, ●]]"), "type parameter A is bounded")
  }
}

object KindSignatureTests {
  object Opaque {
    opaque type Opaque0 = Int
    opaque type Opaque1[A] = List[A]
    opaque type Opaque2[A, B] = Map[A, B]
  }
}
