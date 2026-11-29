package scalean.kernel.semantic

import munit.{FunSuite, Location}

import scalean.kernel.Prelude.*
import scalean.kernel.TermSyntax.*
import scalean.kernel.TestKernel
import scalean.kernel.contract.{KernelConfig, KernelError}
import scalean.kernel.environment.Environment
import scalean.kernel.typing.{Session, TestSession}
import scalean.kernel.term.{BinderInfo, Expr, Level, Literal, LocalSupply, Natural}
import scalean.util.Result

/** Evaluation, weak head normalization and readback of values, construct by construct. */
final class EvaluationSuite extends FunSuite {
  private val (truth, wrapped, box) = (const("True"), const("Wrapped"), const("Box"))
  private val pair = const("Prod.mk", Level.Zero, Level.Zero)(nat, nat, natural(1), natural(2))
  private val relation = const("r")

  private val context: Environment = List(
    axiom("f", arrow(nat, nat)),
    axiom("p", prod(nat, nat)),
    axiom("e", equality(nat, zero, zero)),
    axiom("r", arrow(nat, arrow(nat, prop))),
    axiom(
      "respects",
      pi("a", nat)(a => pi("b", nat)(b => arrow(relation(a, b), equality(nat, const("f")(a), const("f")(b)))))
    ),
    axiom("Nat.pow", arrow(nat, arrow(nat, nat))),
    definition("double", arrow(nat, nat), lambda("n", nat)(n => add(n, n))),
    definition(
      "swap",
      arrow(prod(nat, nat), prod(nat, nat)),
      lambda("q", prod(nat, nat)) { q =>
        const("Prod.mk", Level.Zero, Level.Zero)(
          nat,
          nat,
          Expr.Projection(name("Prod"), 1, q),
          Expr.Projection(
            name("Prod"),
            0,
            q
          )
        )
      }
    ),
    definition("sortOf", sort(u.succ.succ), sort(u.succ), "u"),
    theorem("zeroRefl", equality(nat, zero, zero), refl(nat, zero)),
    opaque("hidden", nat, natural(7)),
    inductive(Nil, 0, inductiveType("Box", prop, "Box.intro" -> pi("n", nat)(_ => arrow(truth, box)))),
    axiom("box", box),
    inductive(Nil, 0, inductiveType("Wrapped", prop, "Wrapped.intro" -> arrow(truth, wrapped))),
    axiom("packed", wrapped)
  ).foldLeft(environment)(TestKernel.admit)

  private def evaluated[T](operation: Session => T)(using Location): T =
    evaluatedWith(LocalSupply())(operation)

  /** `operation` in a session whose checker opens binders with locals of `locals`. */
  private def evaluatedWith[T](locals: LocalSupply)(operation: Session => T)(using Location): T = {
    TestSession.run(context, locals)(operation) match {
      case Result.Ok(result) => result
      case Result.Err(error) => fail(s"evaluation failed: $error")
    }
  }

  /** The term `evaluate` gives, read back. */
  private def core(term: Expr)(using Location): Expr = {
    evaluated(evaluator => Readback.readback(evaluator.evaluate(term, Env.empty)))
  }

  /** The term `whnf` gives, read back. */
  private def normal(term: Expr)(using Location): Expr = {
    evaluated(evaluator => Readback.readback(evaluator.whnf(evaluator.evaluate(term, Env.empty))))
  }

  test("β substitutes the argument in the body, whose own binders stay unevaluated") {
    assertEquals(core(lambda("x", nat)(succ)(zero)), succ(zero))
    val constant = lambda("x", nat)(x => lambda("y", nat)(_ => add(x, x)))
    assertEquals(core(constant(natural(3))), lambda("y", nat)(_ => add(natural(3), natural(3))))
  }

  test("arguments are evaluated when needed, once, and shared nodes share their evaluation") {
    // An argument whose evaluation would fail: a sort applied to a term.
    val unevaluable = Expr.App(Expr.prop, zero)
    val first = lambda("x", nat)(x => lambda("y", nat)(_ => x))
    assertEquals(normal(first(zero, unevaluable)), zero)
    evaluated { evaluator =>
      val shared = add(natural(2), natural(3))
      val (one, other) = (evaluator.delay(shared, Env.empty), evaluator.delay(shared, Env.empty))
      assert(one eq other)
      assert(one.force eq other.force)
      val failing = evaluator.delay(unevaluable, Env.empty)
      intercept[IllegalStateException](failing.force)
    }
  }

  test("ζ binds the value of a let in the environment") {
    assertEquals(core(let("x", nat, natural(4))(x => const("double")(x))), const("double")(natural(4)))
    assertEquals(normal(let("x", nat, natural(4))(x => const("double")(x))), natural(8))
    assertEquals(core(let("x", nat, natural(4))(x => x)), natural(4))
  }

  test("a constant application stays rigid until it is unfolded, once") {
    evaluated { evaluator =>
      val application = evaluator.evaluate(const("double")(const("f")(zero)), Env.empty)
      assertEquals(Readback.readback(application), const("double")(const("f")(zero)))
      val unfolded = evaluator.unfold(application).getOrElse(fail("double unfolds"))
      assertEquals(Readback.readback(unfolded), add(const("f")(zero), const("f")(zero)))
      assert(evaluator.unfold(application).exists(_ eq unfolded))
    }
  }

  test("theorems unfold, and opaque constants and axioms do not") {
    evaluated { evaluator =>
      def unfolds(name: String): Boolean = evaluator.unfold(evaluator.evaluate(const(name), Env.empty)).isDefined
      assertEquals(List("zeroRefl", "hidden", "f").map(unfolds), List(true, false, false))
    }
  }

  test("universe parameters are instantiated where sorts and constants are evaluated") {
    assertEquals(normal(const("sortOf", one)), sort(one.succ))
    assertEquals(core(const("sortOf", one)), const("sortOf", one))
  }

  test("ι: recursors reduce on constructors and on literals, once their major premise is supplied") {
    val count = lambda("k", nat)(_ => lambda("r", nat)(succ))
    assertEquals(normal(natRecursion(zero, count, succ(zero))), natural(1))
    assertEquals(normal(natRecursion(zero, count, natural(3))), natural(3))
    assertEquals(core(natRecursion(zero, count, const("f")(zero))), natRecursion(zero, count, const("f")(zero)))
  }

  test("K-like recursors reduce on any proof of a reflexive equation") {
    val motive = lambda("b", nat)(b => lambda("h", equality(nat, zero, b))(_ => nat))
    assertEquals(core(const("Eq.rec", one, one)(nat, zero, motive, succ(zero), zero, const("e"))), succ(zero))
  }

  test("structure η takes a major premise apart, a proof only when its type eliminates into every sort") {
    val first = lambda("a", nat)(a => lambda("b", nat)(_ => a))
    val recursion =
      const("Prod.rec", one, Level.Zero, Level.Zero)(nat, nat, lambda("q", prod(nat, nat))(_ => nat), first)
    assertEquals(core(recursion(const("p"))), Expr.Projection(name("Prod"), 0, const("p")))
    val unwrap = const("Wrapped.rec", one)(lambda("w", wrapped)(_ => bool), lambda("h", truth)(_ => const("Bool.true")))
    assertEquals(normal(unwrap(const("packed"))), const("Bool.true"))
    val proof = const("Box.rec")(lambda("b", box)(_ => truth), lambda("n", nat)(_ => lambda("h", truth)(h => h)))
    assertEquals(core(proof(const("box"))), proof(const("box")))
  }

  test("projections reduce on constructor applications; a stuck one keeps its structure's term") {
    assertEquals(core(Expr.Projection(name("Prod"), 1, pair)), natural(2))
    val swapped = Expr.Projection(name("Prod"), 0, const("swap")(pair))
    assertEquals(core(swapped), swapped)
    assertEquals(normal(swapped), natural(2))
    evaluated { evaluator =>
      val value = evaluator.evaluate(swapped, Env.empty)
      assertEquals(Readback.readback(evaluator.whnfCoreFull(value)), natural(2))
    }
  }

  test("quotient eliminators compute on Quot.mk") {
    val element = const("Quot.mk", one)(nat, relation, natural(3))
    val lift = const("Quot.lift", one, one)(nat, relation, nat, const("f"), const("respects"), element)
    assertEquals(core(lift), const("f")(natural(3)))
    val beta = lambda("q", const("Quot", one)(nat, relation))(_ => truth)
    val induction = const("Quot.ind", one)(nat, relation, beta, lambda("a", nat)(_ => const("True.intro")), element)
    assertEquals(core(induction), const("True.intro"))
  }

  test("the Nat extension computes on literals in whnf, within the configured bound") {
    assertEquals(normal(add(natural(2), const("double")(natural(3)))), natural(8))
    assertEquals(normal(succ(natural(41))), natural(42))
    assertEquals(core(add(natural(2), natural(3))), add(natural(2), natural(3)))
    val huge = const("Nat.pow")(natural(2), natural(BigInt(10).pow(18)))
    TestSession.run(context)(evaluator => evaluator.whnf(evaluator.evaluate(huge, Env.empty))) match {
      case Result.Err(error) => assert(error.isResourceLimit, clue(error))
      case Result.Ok(value) => fail(s"$huge reduced to $value")
    }
  }

  test("string literals are their constructor form under projections and recursors") {
    val (charType, stringType) = (const("Char"), const("String"))
    val characters = listOf(charType, character(97), character(98))
    assertEquals(normal(Expr.Projection(name("String"), 0, string("ab"))), characters)
    val data =
      const("String.rec", one)(lambda("s", stringType)(_ => list(charType)), lambda("d", list(charType))(d => d))
    assertEquals(normal(data(string("ab"))), characters)
  }

  test("readback substitutes environments into closures, under their binder") {
    val outer = lambda("x", nat)(x => lambda("y", nat)(y => add(x, y)))
    assertEquals(core(outer(const("f")(zero))), lambda("y", nat)(y => add(const("f")(zero), y)))
    val dependent = lambda("x", nat)(x => pi("y", nat)(_ => equality(nat, x, x)))
    assertEquals(core(dependent(natural(1))), pi("y", nat)(_ => equality(nat, natural(1), natural(1))))
  }

  test("locals evaluate to variables, a let-bound local to its definition, and both read back as themselves") {
    val supply = LocalSupply()
    val x = supply.fresh(name("x"), nat, BinderInfo.Default)
    val y = supply.freshLet(name("y"), nat, natural(5))
    evaluatedWith(supply) { evaluator =>
      val application = evaluator.evaluate(add(x.toExpr, y.toExpr), Env.empty)
      assertEquals(Readback.readback(application), add(x.toExpr, y.toExpr))
      assertEquals(Readback.readback(evaluator.evaluate(y.toExpr, Env.empty)), natural(5))
      assertEquals(evaluator.variableOf(x), evaluator.variableOf(x))
    }
  }

  test("environments bind de Bruijn indices from the innermost, and typed entries stand for their value") {
    val literal = Thunk.ready(Value.Lit(Literal.NatValue(Natural.zero)))
    val env = Env.empty :+ Entry.Untyped(literal) :+ Entry.Typed(
      Thunk.ready(Value.Sort(Level.Zero)),
      Thunk.ready(
        Value.Sort(one)
      )
    )
    evaluated { evaluator =>
      assertEquals(Readback.readback(evaluator.evaluate(Expr.BVar(0), env)), prop)
      assertEquals(Readback.readback(evaluator.evaluate(Expr.BVar(1), env)), natural(0))
    }
    intercept[IllegalStateException](env.entry(2))
  }

  test("evaluation failures leave through the kernel scope") {
    val result = TestSession.run(context, config = KernelConfig.of(1).get) { evaluator =>
      evaluator.whnf(evaluator.evaluate(add(natural(200), natural(200)), Env.empty))
    }
    assert(result match {
      case Result.Err(KernelError.ResourceLimitExceeded(_)) => true
      case _ => false
    })
  }
}
