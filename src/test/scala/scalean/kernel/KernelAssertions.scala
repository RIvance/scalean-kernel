package scalean.kernel

import munit.{FunSuite, Location}

import scalean.kernel.Prelude.*
import scalean.kernel.TermSyntax.*
import scalean.kernel.contract.{Admission, KernelConfig, KernelError, KernelScope}
import scalean.kernel.environment.{DefinitionSafety, Environment}
import scalean.kernel.term.{Expr, Level, LocalSupply}
import scalean.kernel.typing.{Session, SyntacticView}
import scalean.util.Result

/**
 * Assertions about reduction and definitional equality in a context: equality is observed through
 * the admission of `Eq.refl` proofs, reduction through a session opened on the context.
 */
trait KernelAssertions { self: FunSuite =>
  def context: Environment

  /** Admits `theorem goal : @Eq tpe left right := @Eq.refl tpe left`. */
  def reflexivity(
    left: Expr,
    right: Expr,
    tpe: Expr,
    level: Level,
    config: KernelConfig = KernelConfig.default
  ): Result[Admission, KernelError] = {
    Kernel.add(context, theorem("goal", equality(tpe, left, right, level), refl(tpe, left, level)), config)
  }

  def assertConvertible(left: Expr, right: Expr, tpe: Expr = nat, level: Level = one)(using Location): Unit = {
    reflexivity(left, right, tpe, level) match {
      case Result.Ok(_) => ()
      case Result.Err(error) => fail(s"$left and $right are not convertible: $error")
    }
  }

  def assertNotConvertible(left: Expr, right: Expr, tpe: Expr = nat, level: Level = one)(using Location): Unit = {
    reflexivity(left, right, tpe, level) match {
      case Result.Err(KernelError.DeclarationTypeMismatch(_, _, _)) => ()
      case other => fail(s"$left and $right should not be convertible, got $other")
    }
  }

  /** The outcome of an operation on terms of a session on the context. */
  def inSession[T](
    operation: SyntacticView => T,
    config: KernelConfig = KernelConfig.default
  ): Result[T, KernelError] = {
    KernelScope.run(operation(SyntacticView(Session(context, config, LocalSupply(), DefinitionSafety.Safe, Nil))))
  }

  def whnfOf(term: Expr)(using Location): Expr = inSession(_.whnf(term)) match {
    case Result.Ok(reduced) => reduced
    case Result.Err(error) => fail(s"$term does not reduce: $error")
  }
}
