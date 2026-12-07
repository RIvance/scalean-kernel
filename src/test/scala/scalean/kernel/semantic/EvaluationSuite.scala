package scalean.kernel.semantic

import java.lang.ref.WeakReference

import munit.{FunSuite, Location}

import scalean.kernel.Prelude.*
import scalean.kernel.Reachability.{collect, released}
import scalean.kernel.TermSyntax.*
import scalean.kernel.TestKernel
import scalean.kernel.contract.{KernelConfig, KernelError}
import scalean.kernel.environment.Environment
import scalean.kernel.typing.{Session, TestSession}
import scalean.kernel.term.{BinderInfo, Code, Expr, Level, Literal, Local, LocalSupply, Natural}
import scalean.util.Result

/** Evaluation, weak head normalization and the terms of values, construct by construct. */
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

  private def evaluated[T](operation: Session => T)(using Location): T = TestSession.resultOf(context)(operation)

  /** The term `evaluate` gives, read back. */
  private def core(term: Expr)(using Location): Expr = {
    evaluated(evaluator => evaluator.thunkOf(term).force.term)
  }

  /** The term `whnf` gives, read back. */
  private def normal(term: Expr)(using Location): Expr = {
    evaluated(evaluator => evaluator.thunkOf(term).force.whnf.term)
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
      // A program binds a subterm it meets twice once: both arguments are one thunk.
      val (first, second) = evaluator.thunkOf(add(shared, shared)).node match {
        case Node.Application(function, argument) => {
          function.node match {
            case Node.Application(_, first) => (first, argument)
            case other => fail(s"unexpected function $other")
          }
        }
        case other => fail(s"unexpected node $other")
      }
      assert(first eq second)
      assert(first.force eq second.force)
      val failing = evaluator.thunkOf(unevaluable)
      intercept[IllegalStateException](failing.force)
    }
  }

  test("ζ binds the value of a let for its body") {
    assertEquals(core(let("x", nat, natural(4))(x => const("double")(x))), const("double")(natural(4)))
    assertEquals(normal(let("x", nat, natural(4))(x => const("double")(x))), natural(8))
    assertEquals(core(let("x", nat, natural(4))(x => x)), natural(4))
  }

  test("a constant application stays rigid until it is unfolded, once") {
    evaluated { evaluator =>
      val application = evaluator.thunkOf(const("double")(const("f")(zero))).force
      assertEquals(application.term, const("double")(const("f")(zero)))
      val unfolded = application.unfolding.getOrElse(fail("double unfolds"))
      assertEquals(unfolded.term, add(const("f")(zero), const("f")(zero)))
      assert(application.unfolding.exists(_ eq unfolded))
    }
  }

  test("a constant is instantiated once per session, so a chain of definitions unfolds in linear time") {
    // chainᵢ₊₂ := chainᵢ₊₁ + chainᵢ: the value of the last one reaches the first along exponentially many paths.
    val length = 60
    val names = (0 to length).map(index => s"chain$index")
    val chain = names.zipWithIndex.map { (chainName, index) =>
      definition(
        chainName,
        nat,
        if index < 2 then natural(1) else add(const(names(index - 1)), const(names(index - 2)))
      )
    }
    val fibonacci = LazyList.iterate((BigInt(1), BigInt(1)))((current, next) => (next, current + next)).map(_._1)
    val environment = chain.foldLeft(context)(TestKernel.admit)
    val term = TestSession.resultOf(environment)(_.thunkOf(const(names.last)).force.whnf.term)
    assertEquals(term, natural(fibonacci(length)))
  }

  test("a term built at different places is reduced once per session, so a chain of doublings is linear") {
    // twiceᵢ₊₁ := both twiceᵢ twiceᵢ with both f g n := f n + g n: `f n` and `g n` are built at two
    // places of `both` and stand for one term, reached along exponentially many paths.
    val length = 60
    val endomorphism = arrow(nat, nat)
    val both = definition(
      "both",
      arrow(endomorphism, arrow(endomorphism, endomorphism)),
      lambda("f", endomorphism)(f => lambda("g", endomorphism)(g => lambda("n", nat)(n => add(f(n), g(n)))))
    )
    val names = (0 to length).map(index => s"twice$index")
    val doublings = names.zipWithIndex.map { (twiceName, index) =>
      definition(
        twiceName,
        endomorphism,
        if index == 0 then lambda("n", nat)(n => n) else const("both")(const(names(index - 1)), const(names(index - 1)))
      )
    }
    val environment = (both +: doublings).foldLeft(context)(TestKernel.admit)
    val term = TestSession.resultOf(environment)(_.thunkOf(const(names.last)(natural(1))).force.whnf.term)
    assertEquals(term, natural(BigInt(2).pow(length)))
  }

  test("theorems unfold, and opaque constants and axioms do not") {
    evaluated { evaluator =>
      def unfolds(name: String): Boolean = evaluator.thunkOf(const(name)).force.unfolding.isDefined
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
      val value = evaluator.thunkOf(swapped).force
      assertEquals(evaluator.whnfCoreFull(value).term, natural(2))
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
    TestSession.run(context)(evaluator => evaluator.thunkOf(huge).force.whnf) match {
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

  test("the term of a closure has its captures in place, under its binder") {
    val outer = lambda("x", nat)(x => lambda("y", nat)(y => add(x, y)))
    assertEquals(core(outer(const("f")(zero))), lambda("y", nat)(y => add(const("f")(zero), y)))
    val dependent = lambda("x", nat)(x => pi("y", nat)(_ => equality(nat, x, x)))
    assertEquals(core(dependent(natural(1))), pi("y", nat)(_ => equality(nat, natural(1), natural(1))))
  }

  test("locals evaluate to variables, a let-bound local to its definition, and both read back as themselves") {
    val supply = LocalSupply()
    val x = supply.fresh(name("x"), nat, BinderInfo.Default)
    val y = supply.freshLet(name("y"), nat, natural(5))
    TestSession.resultOf(context, supply) { evaluator =>
      val application = evaluator.thunkOf(add(x.toExpr, y.toExpr)).force
      assertEquals(application.term, add(x.toExpr, y.toExpr))
      assertEquals(evaluator.thunkOf(y.toExpr).force.term, natural(5))
      assertEquals(evaluator.variableOf(x), evaluator.variableOf(x))
    }
  }

  test("a closure holds exactly the thunks its body reads, and binds its argument after them") {
    evaluated { evaluator =>
      val outer = lambda("x", nat)(x => lambda("y", nat)(y => add(x, y)))
      evaluator.thunkOf(outer(const("f")(zero))).force match {
        case Value.Lambda(_, _, body, _) => {
          // `Nat.add x` does not mention `y`: the inner closure captures it, made once per `x`.
          assertEquals(body.captures.map(_.term), Vector(const("Nat.add")(const("f")(zero))))
          assertEquals(body.instance(evaluator.thunkOf(natural(1))).term, add(const("f")(zero), natural(1)))
        }
        case other => fail(s"unexpected value $other")
      }
    }
  }

  /** The body of `fun x : ℕ => body x`, opened with a fresh variable of the session. */
  private def opened(evaluator: Session, body: Expr => Expr)(using Location): (Variable, Value) = {
    val variable = evaluator.freshVariable(name("x"), evaluator.thunkOf(nat), BinderInfo.Default)
    evaluator.thunkOf(lambda("x", nat)(body)).force match {
      case Value.Lambda(_, _, closure, _) => (variable, closure.instance(variable.thunk))
      case other => fail(s"unexpected value $other")
    }
  }

  test("a value closed over a variable gives it back with an argument for the variable") {
    evaluated { evaluator =>
      val (variable, value) = opened(evaluator, x => add(x, const("f")(zero)))
      val closure = Closure.over(variable, value)
      assertEquals(closure.term, add(Expr.BVar(0), const("f")(zero)))
      assertEquals(closure.instance(evaluator.thunkOf(natural(3))).term, add(natural(3), const("f")(zero)))
      // `f 0` does not mention the variable: the closure captures the value's own thunk.
      val untouched = value match {
        case Value.Applied(_, arguments) => arguments.last
        case other => fail(s"unexpected value $other")
      }
      assert(closure.captures.exists(_ eq untouched))
    }
  }

  test("closing a value over a variable visits each part that mentions it once, however it is shared") {
    // 2^depth paths, depth parts: closed path by path, this would not end.
    val depth = 64
    def dag(base: Expr): Expr = (1 to depth).foldLeft(base)((term, _) => add(term, term))
    evaluated { evaluator =>
      val (variable, value) = opened(evaluator, dag)
      val closure = Closure.over(variable, value)
      assert(closure.delayInstance(evaluator.thunkOf(zero)).same(evaluator.thunkOf(dag(zero))))
    }
  }

  test("a thunk drops its frame once its node is made") {
    evaluated { evaluator =>
      val (thunk, frame) = suspended(evaluator)
      collect()
      assert(frame.get ne null, "the frame is held until the node is made")
      assertEquals(thunk.node.term, const("f")(zero))
      assert(released(frame), "the thunk no longer holds its frame")
      assertEquals(thunk.force.term, const("f")(zero))
    }
  }

  test("a literal keeps none of the literals below it once its constructor form is evaluated") {
    evaluated { evaluator =>
      val literal = Literal.NatValue(Natural.one)
      val below = predecessor(evaluator, literal)
      assert(released(below), "the literal below is held only by the constructor form")
      assertEquals(literal, Literal.NatValue(Natural.one))
    }
  }

  test("the local of a fresh variable holds the terms of its type and definition, not their thunks") {
    evaluated { evaluator =>
      val (bound, defined, thunks) = freshLocals(evaluator)
      assert(released(thunks*), "neither local holds the thunks it was opened on")
      assertEquals((bound.tpe, bound.value), (nat, None))
      assertEquals((defined.tpe, defined.value), (nat, Some(natural(2))))
    }
  }

  /**
   * The locals of a fresh variable of type `Nat` and of a fresh variable defined as `2`, with weak
   * references to the thunks of `Nat` and `2` they were opened on.
   */
  private def freshLocals(evaluator: Session): (Local, Local, Seq[WeakReference[Thunk]]) = {
    val (domain, definition) = (evaluator.thunkOf(nat), evaluator.thunkOf(natural(2)))
    val bound = evaluator.freshVariable(name("x"), domain, BinderInfo.Default).local
    val defined = evaluator.definedVariable(name("y"), domain, definition).local
    (bound, defined, Seq(WeakReference(domain), WeakReference(definition)))
  }

  /** A weak reference to the literal that the constructor form of `literal` applies `Nat.succ` to. */
  private def predecessor(evaluator: Session, literal: Literal)(using Location): WeakReference[Literal] = {
    evaluator.constructorForm(literal) match {
      case Value.Applied(_, Vector(argument)) => {
        argument.force match {
          case Value.Lit(below) => WeakReference(below)
          case other => fail(s"unexpected predecessor $other")
        }
      }
      case other => fail(s"unexpected constructor form $other")
    }
  }

  /** `f 0` delayed in a frame only the thunk holds, and a weak reference to that frame. */
  private def suspended(evaluator: Session): (Thunk, WeakReference[Frame]) = {
    import evaluator.given
    val frame = Frame(Vector(evaluator.thunkOf(const("f")), evaluator.thunkOf(zero)))
    val thunk = Thunk.Suspended(Suspension.Delayed(Code.Application(Code.Slot(0), Code.Slot(1)), frame))
    (thunk, WeakReference(frame))
  }

  test("evaluation failures leave through the kernel scope") {
    val result = TestSession.run(context, config = KernelConfig.of(1).get) { evaluator =>
      evaluator.thunkOf(add(natural(200), natural(200))).force.whnf
    }
    assert(result match {
      case Result.Err(KernelError.ResourceLimitExceeded(_)) => true
      case _ => false
    })
  }
}
