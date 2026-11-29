package scalean.kernel.typing

import munit.ScalaCheckSuite
import org.scalacheck.{Gen, Prop}

import scalean.kernel.Prelude.*
import scalean.kernel.TermSyntax.*
import scalean.kernel.TestKernel
import scalean.kernel.environment.Environment
import scalean.kernel.semantic.{CheckedEvaluator, Env, Readback}
import scalean.kernel.term.{BinderInfo, Expr, Level, Local, LocalSupply}
import scalean.util.Result

/**
 * Evaluation agrees with the syntactic checker's reductions on generated well-typed terms:
 * evaluating and reading back gives the term `whnfCore` gives (with cheap projections), `whnf` on
 * values gives the term `whnf` gives, and both are convertible with the term. The terms combine
 * β-redexes, `let`, glued definitions, literal arithmetic, recursors (including K-like reduction
 * and structure η), quotients and projections, over a free and a `let`-bound local.
 */
final class EvaluationAgreementSuite extends ScalaCheckSuite {
  override def scalaCheckTestParameters = super.scalaCheckTestParameters.withMinSuccessfulTests(1000)

  private val supply = LocalSupply()
  private val free = supply.fresh(name("x"), nat, BinderInfo.Default)
  private val defined = supply.freshLet(name("y"), nat, natural(3))
  private val relation = const("r")
  private val pairType = prod(nat, nat)

  private val context: Environment = List(
    axiom("f", arrow(nat, nat)),
    axiom("p", pairType),
    axiom("e", equality(nat, zero, zero)),
    axiom("r", arrow(nat, arrow(nat, prop))),
    axiom(
      "respects",
      pi("a", nat)(a => pi("b", nat)(b => arrow(relation(a, b), equality(nat, const("f")(a), const("f")(b)))))
    ),
    axiom("quotient", const("Quot", one)(nat, relation)),
    axiom("Nat.sub", arrow(nat, arrow(nat, nat))),
    axiom("Nat.beq", arrow(nat, arrow(nat, bool))),
    axiom("Nat.ble", arrow(nat, arrow(nat, bool))),
    definition("double", arrow(nat, nat), lambda("n", nat)(n => add(n, n))),
    definition(
      "swap",
      arrow(pairType, pairType),
      lambda("q", pairType)(q => pairOf(Expr.Projection(name("Prod"), 1, q), Expr.Projection(name("Prod"), 0, q)))
    ),
    theorem("zeroRefl", equality(nat, zero, zero), refl(nat, zero))
  ).foldLeft(environment)(TestKernel.admit)

  private def pairOf(first: Expr, second: Expr): Expr =
    const("Prod.mk", Level.Zero, Level.Zero)(nat, nat, first, second)

  /** The simple types the generated terms have. */
  private enum Shape {
    case Number, Truth, Pair, Function
  }

  private def typeOf(shape: Shape): Expr = shape match {
    case Shape.Number => nat
    case Shape.Truth => bool
    case Shape.Pair => pairType
    case Shape.Function => arrow(nat, nat)
  }

  /** The bound variables in scope, with their shapes. */
  private type Scope = Vector[(Expr, Shape)]

  private def binder(shape: Shape): Local = supply.fresh(name("v"), typeOf(shape), BinderInfo.Default)

  /** A small natural number, so that recursion on it stays shallow. */
  private val small: Gen[Expr] = Gen.oneOf(
    Gen.choose(0, 4).map(natural(_)),
    Gen.const(succ(succ(zero))),
    Gen.const(free.toExpr),
    Gen.const(const("f")(zero))
  )

  private def term(shape: Shape, depth: Int, scope: Scope): Gen[Expr] = {
    val variables = scope.collect { case (variable, bound) if bound == shape => variable }
    val leaves = leavesOf(shape) ++ variables.map(Gen.const)
    if depth == 0 then Gen.oneOf(leaves).flatMap(identity)
    else Gen.frequency((1 -> Gen.oneOf(leaves).flatMap(identity)) +: compound(shape, depth - 1, scope).map(3 -> _)*)
  }

  private def leavesOf(shape: Shape): Vector[Gen[Expr]] = shape match {
    case Shape.Number => {
      Vector(Gen.choose(0, 4).map(natural(_)), Gen.const(zero), Gen.const(free.toExpr), Gen.const(defined.toExpr))
    }
    case Shape.Truth => Vector(Gen.const(const("Bool.true")), Gen.const(const("Bool.false")))
    case Shape.Pair => Vector(Gen.const(const("p")), Gen.const(pairOf(natural(1), natural(2))))
    case Shape.Function => Vector(Gen.const(const("f")), Gen.const(const("double")))
  }

  /** `let v := value; body` and `(fun v => body) value`, for a body of `shape`. */
  private def bindings(shape: Shape, depth: Int, scope: Scope): Vector[Gen[Expr]] = {
    val let = for {
      bound <- Gen.oneOf(Shape.values.toIndexedSeq)
      value <- term(bound, depth, scope)
      local = supply.freshLet(name("v"), typeOf(bound), value)
      body <- term(shape, depth, scope :+ (local.toExpr -> bound))
    } yield Expr.lambdas(List(local), body)
    val redex = for {
      bound <- Gen.oneOf(Shape.values.toIndexedSeq)
      argument <- term(bound, depth, scope)
      local = binder(bound)
      body <- term(shape, depth, scope :+ (local.toExpr -> bound))
    } yield Expr.App(Expr.lambdas(List(local), body), argument)
    Vector(let, redex)
  }

  private def compound(shape: Shape, depth: Int, scope: Scope): Vector[Gen[Expr]] = {
    def sub(of: Shape): Gen[Expr] = Gen.lzy(term(of, depth, scope))
    val specific = shape match {
      case Shape.Number => numbers(depth, scope, sub)
      case Shape.Truth => {
        Vector(
          Gen.zip(sub(Shape.Number), sub(Shape.Number)).map((a, b) => const("Nat.beq")(a, b)),
          Gen.zip(sub(Shape.Number), sub(Shape.Number)).map((a, b) => const("Nat.ble")(a, b))
        )
      }
      case Shape.Pair => {
        Vector(
          Gen.zip(sub(Shape.Number), sub(Shape.Number)).map(pairOf),
          sub(Shape.Pair).map(const("swap")(_))
        )
      }
      case Shape.Function => {
        val abstraction = Gen.const(()).flatMap { _ =>
          val local = binder(Shape.Number)
          term(Shape.Number, depth, scope :+ (local.toExpr -> Shape.Number)).map(Expr.lambdas(List(local), _))
        }
        Vector(abstraction, sub(Shape.Number).map(n => const("Nat.add")(n)))
      }
    }
    specific ++ bindings(shape, depth, scope)
  }

  private def numbers(depth: Int, scope: Scope, sub: Shape => Gen[Expr]): Vector[Gen[Expr]] = {
    val number = sub(Shape.Number)
    val conditional = for {
      condition <- sub(Shape.Truth)
      (whenFalse, whenTrue) <- Gen.zip(number, number)
    } yield const("Bool.rec", one)(lambda("b", bool)(_ => nat), whenFalse, whenTrue, condition)
    val recursion = for {
      base <- number
      (predecessor, result) = (binder(Shape.Number), binder(Shape.Number))
      step <-
        term(Shape.Number, depth, scope :+ (predecessor.toExpr -> Shape.Number) :+ (result.toExpr -> Shape.Number))
      major <- small
    } yield natRecursion(base, Expr.lambdas(List(predecessor, result), step), major)
    val reflexive = for {
      minor <- number
      proof <- Gen.oneOf(const("e"), refl(nat, zero), const("zeroRefl"))
    } yield {
      val motive = lambda("b", nat)(b => lambda("h", equality(nat, zero, b))(_ => nat))
      const("Eq.rec", one, one)(nat, zero, motive, minor, zero, proof)
    }
    val pairRecursion = for {
      structure <- sub(Shape.Pair)
      (first, second) = (binder(Shape.Number), binder(Shape.Number))
      body <- term(Shape.Number, depth, scope :+ (first.toExpr -> Shape.Number) :+ (second.toExpr -> Shape.Number))
    } yield {
      val motive = lambda("q", pairType)(_ => nat)
      const(
        "Prod.rec",
        one,
        Level.Zero,
        Level.Zero
      )(nat, nat, motive, Expr.lambdas(List(first, second), body), structure)
    }
    val lifted = for {
      element <- Gen.oneOf(number.map(const("Quot.mk", one)(nat, relation, _)), Gen.const(const("quotient")))
    } yield const("Quot.lift", one, one)(nat, relation, nat, const("f"), const("respects"), element)
    Vector(
      number.map(succ),
      Gen.zip(number, number).map(add),
      Gen.zip(number, number).map(mul),
      Gen.zip(number, number).map((a, b) => const("Nat.sub")(a, b)),
      number.map(const("double")(_)),
      number.map(const("f")(_)),
      Gen.zip(sub(Shape.Function), number).map((function, argument) => function(argument)),
      Gen.zip(sub(Shape.Pair), Gen.oneOf(0, 1)).map((structure, field) =>
        Expr.Projection(name("Prod"), field, structure)
      ),
      conditional,
      recursion,
      reflexive,
      pairRecursion,
      lifted
    )
  }

  private val terms: Gen[Expr] = for {
    shape <- Gen.oneOf(Shape.values.toIndexedSeq)
    depth <- Gen.choose(0, 4)
    generated <- term(shape, depth, Vector.empty)
  } yield generated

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
    val outcome = CheckedEvaluator.run(context, supply) { evaluator =>
      val checker = evaluator.checker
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
