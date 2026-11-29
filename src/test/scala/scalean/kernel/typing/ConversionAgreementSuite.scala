package scalean.kernel.typing

import munit.ScalaCheckSuite
import org.scalacheck.{Gen, Prop}
import org.scalacheck.rng.Seed

import scalean.kernel.contract.{KernelConfig, KernelError, KernelScope}
import scalean.kernel.environment.DefinitionSafety
import scalean.kernel.semantic.Env
import scalean.kernel.term.Expr
import scalean.util.Result

/**
 * Conversion on values agrees with the syntactic checker's definitional equality on generated pairs
 * of well-typed terms (`GeneratedTerms.pairs`), in standard and in eager mode.
 */
final class ConversionAgreementSuite extends ScalaCheckSuite {
  override def scalaCheckTestParameters = super.scalaCheckTestParameters.withMinSuccessfulTests(1000)

  private val generated = GeneratedTerms()
  import generated.{context, pairs, supply}

  /** A syntactic checker over the generated context, opening binders with the generated supply. */
  private def checker(using KernelScope): TypeChecker = {
    TypeChecker(context, KernelConfig.default, supply, DefinitionSafety.Safe, Nil)
  }

  private def syntactic(left: Expr, right: Expr, mode: ConversionMode): Result[Boolean, KernelError] = {
    KernelScope.run {
      val session = checker
      mode match {
        case ConversionMode.Standard => session.isDefEq(left, right)
        case ConversionMode.Eager => session.withEagerReduction(session.isDefEq(left, right))
      }
    }
  }

  private def onValues(left: Expr, right: Expr, mode: ConversionMode): Result[Boolean, KernelError] = {
    TestSession.run(context, supply) { session =>
      session.convertible(session.evaluate(left, Env.empty), session.evaluate(right, Env.empty), mode)
    }
  }

  private def wellTyped(term: Expr): Boolean = KernelScope.run(checker.check(term)).isOk

  property("conversion on values gives the syntactic checker's answers, in both modes") {
    Prop.forAll(pairs) { (left, right) =>
      assert(wellTyped(left) && wellTyped(right), s"the pair\n  $left\n  $right\nis ill-typed")
      ConversionMode.values.foreach { mode =>
        val (expected, found) = (syntactic(left, right, mode), onValues(left, right, mode))
        if found != expected then {
          fail(s"in $mode mode, on\n  $left\n  $right\nthe session answers $found, the checker $expected")
        }
      }
      true
    }
  }

  test("the generated pairs are convertible as often as not") {
    val sample = (0L until 400L).flatMap(seed => pairs(Gen.Parameters.default, Seed(seed)))
    val answers = sample.map((left, right) => syntactic(left, right, ConversionMode.Standard))
    val equal = answers.count(_ == Result.Ok(true))
    val unequal = answers.count(_ == Result.Ok(false))
    assert(equal > sample.size / 4 && unequal > sample.size / 4, clue((sample.size, equal, unequal)))
  }
}
