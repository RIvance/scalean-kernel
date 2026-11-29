package scalean.kernel.typing

import munit.ScalaCheckSuite
import org.scalacheck.Prop

import scalean.kernel.contract.KernelError
import scalean.kernel.semantic.Env
import scalean.util.Result

/**
 * The checker on generated terms (`GeneratedTerms`): a well-typed term checks at its type, a term
 * with a fault is rejected with the fault's kind of error, terms related by a rule of definitional
 * equality are convertible and terms that differ are not, and weak head normalization preserves
 * the type and the term.
 */
final class CheckingPropertiesSuite extends ScalaCheckSuite {
  override def scalaCheckTestParameters = super.scalaCheckTestParameters.withMinSuccessfulTests(1000)

  private val generated = GeneratedTerms()
  import generated.{context, illTyped, pairs, supply, terms}

  /** An operation on a session over the generated context, opening binders with the generated supply. */
  private def inSession[T](operation: Session => T): Result[T, KernelError] =
    TestSession.run(context, supply)(operation)

  /** The kind of an error: its case, and the reason of an invalid projection. */
  private def kind(error: KernelError): String = error match {
    case KernelError.InvalidProjection(_, reason) => s"InvalidProjection.${reason.productPrefix}"
    case _ => error.productPrefix
  }

  property("a well-typed term checks, at its type") {
    Prop.forAll(terms) { typed =>
      val verdict = inSession { session =>
        session.isDefEq(session.check(typed.term, Env.empty), session.evaluate(typed.tpe, Env.empty))
      }
      assertEquals(verdict, Result.Ok(true), typed.term)
      true
    }
  }

  property("a term with a fault is rejected, with the fault's kind of error") {
    Prop.forAll(illTyped) { fault =>
      inSession(session => session.check(fault.term, Env.empty)) match {
        case Result.Err(error) => assertEquals(kind(error), fault.kind, fault.term)
        case Result.Ok(tpe) => fail(s"${fault.term} is accepted at $tpe")
      }
      true
    }
  }

  property("terms related by a rule are convertible, terms that differ are not, and an answer does not change") {
    Prop.forAll(pairs) { pair =>
      val answers = inSession { session =>
        def compared = session.isDefEq(session.evaluate(pair.left, Env.empty), session.evaluate(pair.right, Env.empty))
        (compared, compared)
      }
      answers match {
        case Result.Ok((first, second)) => {
          assertEquals(second, first, pair)
          pair.convertible.foreach(expected => assertEquals(first, expected, pair))
        }
        case Result.Err(error) => fail(s"comparing $pair failed: $error")
      }
      true
    }
  }

  property("weak head normalization preserves the type and the term, up to conversion") {
    Prop.forAll(terms) { typed =>
      val verdict = inSession { session =>
        val value = session.evaluate(typed.term, Env.empty)
        val normal = value.whnf
        // The `Nat` extension computes on `let`-bound locals in `whnf`, but in conversion only in eager mode.
        val sameTerm = session.convertible(normal, value, ConversionMode.Eager)
        (session.isDefEq(normal.tpe, session.evaluate(typed.tpe, Env.empty)), sameTerm, normal.whnf eq normal)
      }
      assertEquals(verdict, Result.Ok((true, true, true)), typed.term)
      true
    }
  }
}
