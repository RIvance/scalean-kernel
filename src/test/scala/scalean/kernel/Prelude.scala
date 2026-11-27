package scalean.kernel

import scalean.kernel.TermSyntax.*
import scalean.kernel.contract.{Admission, KernelConfig, KernelError}
import scalean.kernel.environment.{Declaration, Environment}
import scalean.kernel.term.{Expr, Level}
import scalean.util.Result

/** Admission for tests: failures of declarations expected to be valid are test failures. */
object TestKernel {
  def add(
    environment: Environment,
    declaration: Declaration,
    config: KernelConfig = KernelConfig.default
  ): Admission = {
    Kernel.add(environment, declaration, config) match {
      case Result.Ok(admission) => admission
      case Result.Err(error) => throw new AssertionError(s"${declaration.displayName} was rejected: $error")
    }
  }

  def admit(environment: Environment, declaration: Declaration): Environment = add(environment, declaration).environment

  def rejection(
    environment: Environment,
    declaration: Declaration,
    config: KernelConfig = KernelConfig.default
  ): KernelError = {
    Kernel.add(environment, declaration, config) match {
      case Result.Ok(_) => throw new AssertionError(s"${declaration.displayName} was admitted")
      case Result.Err(error) => error
    }
  }
}

/** A small prelude, admitted by the kernel itself: the types and definitions the tests use. */
object Prelude {
  val u: Level = param("u")
  val v: Level = param("v")
  val one: Level = Level.Zero.succ

  val nat: Expr = const("Nat")
  val zero: Expr = const("Nat.zero")
  val bool: Expr = const("Bool")

  def succ(value: Expr): Expr = const("Nat.succ")(value)

  def add(left: Expr, right: Expr): Expr = const("Nat.add")(left, right)

  def mul(left: Expr, right: Expr): Expr = const("Nat.mul")(left, right)

  def equality(tpe: Expr, left: Expr, right: Expr, level: Level = one): Expr = const("Eq", level)(tpe, left, right)

  def refl(tpe: Expr, value: Expr, level: Level = one): Expr = const("Eq.refl", level)(tpe, value)

  def prod(first: Expr, second: Expr): Expr = const("Prod", Level.Zero, Level.Zero)(first, second)

  def list(element: Expr, level: Level = Level.Zero): Expr = const("List", level)(element)

  /** `[e₁, …, eₙ]` at a type of `Type`. */
  def listOf(element: Expr, entries: Expr*): Expr = {
    entries.foldRight(const("List.nil", Level.Zero)(element))(const("List.cons", Level.Zero)(element, _, _))
  }

  def character(codePoint: Int): Expr = const("Char.ofNat")(natural(codePoint))

  /** `Nat.rec` into `Nat`: `natRecursion(z, s, n)` with `s : Nat → Nat → Nat`. */
  def natRecursion(zeroCase: Expr, succCase: Expr, major: Expr): Expr = {
    const("Nat.rec", one)(lambda("n", nat)(_ => nat), zeroCase, succCase, major)
  }

  val declarations: List[Declaration] = List(
    inductive(Nil, 0, inductiveType("Nat", type0, "Nat.zero" -> nat, "Nat.succ" -> arrow(nat, nat))),
    inductive(
      List("u"),
      2,
      inductiveType(
        "Eq",
        implicitPi("α", sort(u))(alpha => arrow(alpha, arrow(alpha, prop))),
        "Eq.refl" -> implicitPi("α", sort(u))(alpha => pi("a", alpha)(a => const("Eq", u)(alpha, a, a)))
      )
    ),
    Declaration.QuotientDeclaration,
    inductive(Nil, 0, inductiveType("Bool", type0, "Bool.false" -> bool, "Bool.true" -> bool)),
    inductive(List("u"), 0, inductiveType("PUnit", sort(u), "PUnit.unit" -> const("PUnit", u))),
    inductive(Nil, 0, inductiveType("True", prop, "True.intro" -> const("True"))),
    inductive(
      List("u", "v"),
      2,
      inductiveType(
        "Prod",
        pi("α", sort(u.succ))(_ => pi("β", sort(v.succ))(_ => sort(Level.Max(u, v).succ))),
        "Prod.mk" -> implicitPi("α", sort(u.succ)) { alpha =>
          implicitPi("β", sort(v.succ)) { beta =>
            pi("fst", alpha)(_ => pi("snd", beta)(_ => const("Prod", u, v)(alpha, beta)))
          }
        }
      )
    ),
    inductive(
      List("u"),
      1,
      inductiveType(
        "List",
        pi("α", sort(u.succ))(_ => sort(u.succ)),
        "List.nil" -> implicitPi("α", sort(u.succ))(alpha => const("List", u)(alpha)),
        "List.cons" -> implicitPi("α", sort(u.succ)) { alpha =>
          pi("head", alpha)(_ => pi("tail", const("List", u)(alpha))(_ => const("List", u)(alpha)))
        }
      )
    ),
    inductive(Nil, 0, inductiveType("Char", type0, "Char.ofNat" -> arrow(nat, const("Char")))),
    inductive(
      Nil,
      0,
      inductiveType("String", type0, "String.ofList" -> pi("data", list(const("Char")))(_ => const("String")))
    ),
    definition(
      "Nat.add",
      arrow(nat, arrow(nat, nat)),
      lambda("n", nat)(n => lambda("m", nat)(m => natRecursion(n, lambda("k", nat)(_ => lambda("r", nat)(succ)), m)))
    ),
    definition(
      "Nat.mul",
      arrow(nat, arrow(nat, nat)),
      lambda("n", nat)(n =>
        lambda("m", nat)(m => natRecursion(zero, lambda("k", nat)(_ => lambda("r", nat)(add(_, n))), m))
      )
    )
  )

  lazy val environment: Environment = declarations.foldLeft(Environment.empty)(TestKernel.admit)
}
