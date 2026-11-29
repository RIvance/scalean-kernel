package scalean.kernel.typing

import munit.FunSuite

import scalean.kernel.{KernelAssertions, TestKernel}
import scalean.kernel.Prelude.*
import scalean.kernel.TermSyntax.*
import scalean.kernel.contract.{KernelConfig, KernelError}
import scalean.kernel.environment.Environment
import scalean.kernel.term.{Expr, Level}
import scalean.util.{Result, UnorderedPair}

/** Definitional equality, observed through the admission of `Eq.refl` proofs. */
final class ConversionSuite extends FunSuite, KernelAssertions {
  private val (function, relation, respects) = (const("f"), const("r"), const("respects"))

  val context: Environment = List(
    axiom("f", arrow(nat, nat)),
    axiom("P", prop),
    axiom("h₁", const("P")),
    axiom("h₂", const("P")),
    axiom("p", prod(nat, nat)),
    axiom("x", const("PUnit", one)),
    axiom("y", const("PUnit", one)),
    axiom("e", equality(nat, zero, zero)),
    axiom("r", arrow(nat, arrow(nat, prop))),
    axiom(
      "respects",
      pi("a", nat)(a => pi("b", nat)(b => arrow(relation(a, b), equality(nat, function(a), function(b)))))
    ),
    definition("two", nat, succ(succ(zero)))
  ).foldLeft(environment)(TestKernel.admit)

  private def successor(n: Expr): Expr = lambda("k", nat)(_ => lambda("r", nat)(_ => succ(n)))

  test("β, ζ and δ") {
    assertConvertible(lambda("n", nat)(succ)(zero), succ(zero))
    assertConvertible(let("n", nat, zero)(succ), succ(zero))
    assertConvertible(const("two"), succ(succ(zero)))
  }

  test("ι: recursors reduce on constructors and on literals") {
    val count = lambda("k", nat)(_ => lambda("r", nat)(succ))
    assertConvertible(natRecursion(zero, count, succ(succ(zero))), const("two"))
    assertConvertible(natRecursion(zero, count, natural(3)), natural(3))
    assertConvertible(add(const("two"), const("two")), succ(succ(succ(succ(zero)))))
    assertNotConvertible(natRecursion(zero, successor(zero), zero), succ(zero))
  }

  test("η for functions") {
    assertConvertible(lambda("n", nat)(n => function(n)), function, arrow(nat, nat))
  }

  test("proofs of a proposition are equal") {
    assertConvertible(const("h₁"), const("h₂"), const("P"), Level.Zero)
  }

  test("η for structures, and unit-like types") {
    val (first, second) = (Expr.Projection(name("Prod"), 0, const("p")), Expr.Projection(name("Prod"), 1, const("p")))
    assertConvertible(const("Prod.mk", Level.Zero, Level.Zero)(nat, nat, first, second), const("p"), prod(nat, nat))
    assertConvertible(const("x"), const("y"), const("PUnit", one))
  }

  test("Nat literals: arithmetic by the extension, and constructor forms") {
    assertConvertible(add(natural(2), natural(3)), natural(5))
    assertConvertible(mul(natural(123456789), natural(987654321)), natural(BigInt("121932631112635269")))
    assertConvertible(succ(natural(4)), natural(5))
    assertConvertible(natural(0), zero)
    assertConvertible(natural(2), const("two"))
    assertNotConvertible(add(natural(2), natural(2)), natural(5))
    assertNotConvertible(zero, succ(zero))
  }

  test("K-like reduction applies to any proof of a reflexive equation") {
    val motive = lambda("b", nat)(b => lambda("h", equality(nat, zero, b))(_ => nat))
    assertConvertible(const("Eq.rec", one, one)(nat, zero, motive, succ(zero), zero, const("e")), succ(zero))
  }

  test("Quot.lift computes on Quot.mk") {
    val quotient = const("Quot.mk", one)(nat, relation, zero)
    assertConvertible(const("Quot.lift", one, one)(nat, relation, nat, function, respects, quotient), function(zero))
  }

  test("literal arithmetic beyond the configured bound is declined, not rejected") {
    val bounded = KernelConfig.of(2).get
    reflexivity(mul(natural(1000), natural(1000)), natural(0), nat, one, bounded) match {
      case Result.Err(error) => assert(error.isResourceLimit, clue(error))
      case Result.Ok(_) => fail("the product exceeds the bound")
    }
  }

  test("pairs of terms hash symmetrically, and pairs of equal terms do not all collide") {
    val (left, right) = (succ(zero), natural(7))
    assertEquals(UnorderedPair(left, right), UnorderedPair(right, left))
    assertEquals(UnorderedPair(left, right).hashCode, UnorderedPair(right, left).hashCode)
    val diagonal = (0 to 63).map(value => UnorderedPair(natural(value), natural(value)).hashCode).toSet
    assertEquals(diagonal.size, 64)
  }
}
