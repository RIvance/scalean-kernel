package scalean.kernel.typing

import munit.ScalaCheckSuite
import org.scalacheck.Prop

import scalean.kernel.semantic.{Env, Readback}
import scalean.kernel.term.Expr
import scalean.util.Result

/**
 * Evaluation agrees with the syntactic checker's reductions on generated well-typed terms
 * (`GeneratedTerms`): evaluating and reading back gives the term `whnfCore` gives (with cheap
 * projections), `whnf` on values gives the term `whnf` gives, and both are convertible with the
 * term.
 */
final class EvaluationAgreementSuite extends ScalaCheckSuite {
  override def scalaCheckTestParameters = super.scalaCheckTestParameters.withMinSuccessfulTests(1000)

  private val generated = GeneratedTerms()
  import generated.{context, supply, terms}

  private def same(evaluated: Expr, reduced: Expr, what: String, term: Expr): Unit = {
    if evaluated != reduced then {
      fail(s"$what disagree on\n  $term\nevaluation gives\n  $evaluated\nthe checker gives\n  $reduced")
    }
  }

  /**
   * The three agreements on one term, in one session; a failure names the term and both sides.
   * Convertibility is checked in eager mode: `whnf` evaluates literal arithmetic on `let`-bound
   * locals, which conversion does only in that mode.
   */
  private def agrees(term: Expr): Boolean = {
    val outcome = TestSession.beside(context, supply) { (evaluator, checker) =>
      checker.check(term)
      val value = evaluator.evaluate(term, Env.empty)
      val (core, normal) = (Readback.readback(value), Readback.readback(evaluator.whnf(value)))
      same(core, checker.whnfCore(term, ProjectionReduction.Cheap), "evaluation and whnfCore", term)
      same(normal, checker.whnf(term), "whnf on values and whnf", term)
      List(core, normal).foreach { reduct =>
        if !checker.withEagerReduction(checker.isDefEq(reduct, term)) then {
          fail(s"the reduct\n  $reduct\nis not convertible with\n  $term")
        }
      }
    }
    outcome match {
      case Result.Ok(()) => true
      case Result.Err(error) => fail(s"$term failed: $error")
    }
  }

  property("evaluation, read back, agrees with the checker's reductions on well-typed terms") {
    Prop.forAll(terms)(agrees)
  }
}
