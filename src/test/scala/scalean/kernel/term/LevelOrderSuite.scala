package scalean.kernel.term

import munit.ScalaCheckSuite
import org.scalacheck.{Gen, Prop}

/** The level order agrees with evaluating both sides under every small valuation. */
final class LevelOrderSuite extends ScalaCheckSuite {
  private val parameterNames = List(Name.of("u"), Name.of("v"))

  private def evaluate(level: Level, valuation: Map[Name, Int]): Int = level match {
    case Level.Zero => 0
    case Level.Succ(predecessor) => evaluate(predecessor, valuation) + 1
    case Level.Max(left, right) => math.max(evaluate(left, valuation), evaluate(right, valuation))
    case Level.IMax(left, right) => {
      val rightValue = evaluate(right, valuation)
      if rightValue == 0 then 0 else math.max(evaluate(left, valuation), rightValue)
    }
    case Level.Param(name) => valuation(name)
  }

  private val valuations: List[Map[Name, Int]] = for {
    first <- (0 to 6).toList
    second <- (0 to 6).toList
  } yield Map(parameterNames(0) -> first, parameterNames(1) -> second)

  private def holdsEverywhere(greater: Level, smaller: Level): Boolean = {
    valuations.forall(valuation => evaluate(greater, valuation) >= evaluate(smaller, valuation))
  }

  private def levels(depth: Int): Gen[Level] = {
    val leaves = Gen.oneOf(
      Gen.const(Level.Zero),
      Gen.oneOf(parameterNames).map(Level.Param(_)),
      Gen.choose(1, 2).map(Level.ofNat)
    )
    if depth == 0 then leaves
    else
      Gen.frequency(
        2 -> leaves,
        1 -> levels(depth - 1).map(_.succ),
        2 -> Gen.zip(levels(depth - 1), levels(depth - 1)).map(Level.Max(_, _)),
        3 -> Gen.zip(levels(depth - 1), levels(depth - 1)).map(Level.IMax(_, _))
      )
  }

  property("isGeq holds exactly when the inequality holds under every valuation") {
    Prop.forAll(levels(3), levels(3)) { (greater, smaller) =>
      LevelOrder.isGeq(greater, smaller) == holdsEverywhere(greater, smaller)
    }
  }

  test("closed imax levels are evaluated") {
    assert(LevelOrder.isEquivalent(Level.IMax(Level.one, Level.Zero).succ, Level.one))
    assert(LevelOrder.isEquivalent(Level.IMax(Level.Zero, Level.one).succ, Level.ofNat(2)))
  }

  test("imax with an accumulated successor is not below its argument") {
    val u = Level.Param(parameterNames(0))
    val v = Level.Param(parameterNames(1))
    assert(!LevelOrder.isGeq(Level.IMax(u, v), Level.IMax(u, v).succ))
    assert(!LevelOrder.isEquivalent(Level.IMax(Level.Zero, v), Level.IMax(Level.Zero, v).succ))
  }
}
