package scalean.kernel.typing

import munit.ScalaCheckSuite
import org.scalacheck.Prop

import scalean.kernel.contract.{KernelConfig, KernelError, KernelScope}
import scalean.kernel.environment.DefinitionSafety
import scalean.kernel.semantic.{Env, Readback}
import scalean.kernel.term.Expr
import scalean.util.Result

/**
 * Inference on values agrees with the syntactic checker on generated terms (`GeneratedTerms`): a
 * well-typed term is accepted by both, with convertible types, and a term with a fault is
 * rejected by both, with the same kind of error.
 */
final class InferenceAgreementSuite extends ScalaCheckSuite {
  override def scalaCheckTestParameters = super.scalaCheckTestParameters.withMinSuccessfulTests(1000)

  private val generated = GeneratedTerms()
  import generated.{context, illTyped, supply, terms}

  /** A syntactic checker over the generated context, opening binders with the generated supply. */
  private def checker(using KernelScope): TypeChecker = {
    TypeChecker(context, KernelConfig.default, supply, DefinitionSafety.Safe, Nil)
  }

  /** The verdicts of the syntactic checker and of the session, each in its own scope; the session's type read back. */
  private def verdicts(term: Expr): (Result[Expr, KernelError], Result[Expr, KernelError]) = {
    val syntactic = KernelScope.run(checker.check(term))
    val semantic = TestSession.run(context, supply)(session => Readback.readback(session.check(term, Env.empty)))
    (syntactic, semantic)
  }

  /** The kind of an error: its case, and the reason of an invalid projection. */
  private def kind(error: KernelError): (Int, Option[Int]) = error match {
    case KernelError.InvalidProjection(_, reason) => (error.ordinal, Some(reason.ordinal))
    case _ => (error.ordinal, None)
  }

  private def agree(term: Expr, verdicts: (Result[Expr, KernelError], Result[Expr, KernelError])): Unit =
    verdicts match {
      case (Result.Ok(expected), Result.Ok(inferred)) => {
        if KernelScope.run(checker.isDefEq(inferred, expected)) != Result.Ok(true) then {
          fail(s"the types of\n  $term\ndiffer: the session infers\n  $inferred\nthe checker infers\n  $expected")
        }
      }
      case (Result.Err(expected), Result.Err(found)) => {
        if kind(found) != kind(expected) then {
          fail(s"the errors on\n  $term\ndiffer: the session gives\n  $found\nthe checker gives\n  $expected")
        }
      }
      case (expected, found) =>
        fail(s"the verdicts on\n  $term\ndiffer: the session gives\n  $found\nthe checker gives\n  $expected")
    }

  property("well-typed terms are accepted by both checkers, with convertible types") {
    Prop.forAll(terms) { term =>
      agree(term, verdicts(term))
      true
    }
  }

  property("terms with a fault are rejected by both checkers, with the same kind of error") {
    Prop.forAll(illTyped) { term =>
      val both = verdicts(term)
      assert(!both._1.isOk, s"the fault in $term is no fault")
      agree(term, both)
      true
    }
  }
}
