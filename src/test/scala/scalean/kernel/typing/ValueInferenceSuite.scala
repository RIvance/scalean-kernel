package scalean.kernel.typing

import munit.{FunSuite, Location}

import scalean.kernel.Prelude.*
import scalean.kernel.TermSyntax.*
import scalean.kernel.TestKernel
import scalean.kernel.contract.{KernelConfig, KernelError, ProjectionError}
import scalean.kernel.environment.{ConstantInfo, ConstantVal, Declaration, DefinitionSafety, Environment}
import scalean.kernel.semantic.{Entry, Env, Readback, Thunk, Value}
import scalean.kernel.term.{BinderInfo, Expr, Level, LocalSupply}
import scalean.util.Result

/** Inference and checking on values, rule by rule, and the types of values. */
final class ValueInferenceSuite extends FunSuite {
  private val (box, truth) = (const("Box"), const("True"))

  private val context: Environment = List(
    axiom("f", arrow(nat, nat)),
    axiom("p", prod(nat, nat)),
    axiom("P", arrow(nat, prop)),
    axiom("p₁₀₂₄", const("P")(natural(1024))),
    axiom("Nat.pow", arrow(nat, arrow(nat, nat))),
    definition(
      "eagerReduce",
      implicitPi("α", sort(u))(alpha => arrow(alpha, alpha)),
      lambda("α", sort(u))(alpha => lambda("a", alpha)(a => a)),
      "u"
    ),
    inductive(Nil, 0, inductiveType("Box", prop, "Box.intro" -> pi("n", nat)(_ => arrow(truth, box)))),
    axiom("box", box),
    Declaration.AxiomDeclaration(ConstantInfo.Axiom(ConstantVal(name("hazard"), Nil, nat), isUnsafe = true))
  ).foldLeft(environment)(TestKernel.admit)

  /** The type of `term` checked by a session, read back. */
  private def checked(term: Expr, levelParams: List[String] = Nil, locals: LocalSupply = LocalSupply()) = {
    TestSession.run(context, locals, levelParams.map(name))(session =>
      Readback.readback(session.check(term, Env.empty))
    )
  }

  private def typeOf(term: Expr)(using Location): Expr = checked(term) match {
    case Result.Ok(tpe) => tpe
    case Result.Err(error) => fail(s"$term is rejected: $error")
  }

  private def rejection(term: Expr, safety: DefinitionSafety = DefinitionSafety.Safe)(using Location): KernelError = {
    TestSession.run(context, safety = safety)(_.check(term, Env.empty)) match {
      case Result.Err(error) => error
      case Result.Ok(tpe) => fail(s"$term is accepted at $tpe")
    }
  }

  /** Whether the session finds two closed terms definitionally equal. */
  private def convertible(left: Expr, right: Expr)(using Location): Boolean = {
    TestSession.run(context)(session =>
      session.isDefEq(session.evaluate(left, Env.empty), session.evaluate(right, Env.empty))
    ) match {
      case Result.Ok(equal) => equal
      case Result.Err(error) => fail(s"conversion failed: $error")
    }
  }

  test("Sort: a sort has the next sort, at declared universe parameters only") {
    assertEquals(checked(sort(u), List("u")), Result.Ok(sort(u.succ)))
    assertEquals(checked(sort(u)), Result.Err(KernelError.UndeclaredLevelParameter(name("u"))))
  }

  test("Const: a constant has its type at the levels given, and is referred to as its safety allows") {
    assertEquals(typeOf(const("Nat.add")), arrow(nat, arrow(nat, nat)))
    assertEquals(typeOf(const("Eq", one)), implicitPi("α", sort(one))(alpha => arrow(alpha, arrow(alpha, prop))))
    assertEquals(rejection(const("Missing")), KernelError.UnknownConstant(name("Missing")))
    assertEquals(rejection(const("Nat.add", one)), KernelError.LevelArityMismatch(name("Nat.add"), 0, 1))
    assertEquals(rejection(const("hazard")), KernelError.UnsafeReference(name("hazard")))
    assert(TestSession.run(context, safety = DefinitionSafety.Unsafe)(_.check(const("hazard"), Env.empty)).isOk)
  }

  test("variables: a bound variable has its entry's type, a local its own; a loose one is rejected") {
    TestSession.run(context) { session =>
      val env = Env.empty :+ Entry.Typed(Thunk.ready(Value.Sort(Level.Zero)), Thunk.ready(Value.Sort(one)))
      assertEquals(Readback.readback(session.check(Expr.BVar(0), env)), type0)
    }
    val locals = LocalSupply()
    val x = locals.fresh(name("x"), nat, BinderInfo.Default)
    assertEquals(checked(x.toExpr, locals = locals), Result.Ok(nat))
    assert(rejection(succ(Expr.BVar(0))).isInstanceOf[KernelError.LooseBoundVariable])
  }

  test("App: an argument must have the domain's type, and only a function is applied") {
    assertEquals(typeOf(const("f")(zero)), nat)
    assertEquals(typeOf(const("Eq.refl", one)(nat, zero)), equality(nat, zero, zero))
    assert(rejection(succ(const("Bool.true"))).isInstanceOf[KernelError.ArgumentTypeMismatch])
    assert(rejection(zero(zero)).isInstanceOf[KernelError.FunctionExpected])
  }

  test("Lambda: the type of a λ is the Π of its body's type; a domain must be a type") {
    assertEquals(typeOf(lambda("x", nat)(succ)), arrow(nat, nat))
    val dependent = lambda("α", type0)(alpha => lambda("a", alpha)(a => a))
    assertEquals(typeOf(dependent), pi("α", type0)(alpha => arrow(alpha, alpha)))
    assert(rejection(Expr.Lambda(
      name("x"),
      zero,
      Expr.BVar(0),
      BinderInfo.Default
    )).isInstanceOf[KernelError.SortExpected])
  }

  test("Pi: a Π is in the imax of its domain's and codomain's sorts") {
    assertEquals(typeOf(arrow(nat, nat)), type0)
    TestSession.run(context, levelParams = List(name("u"), name("v"))) { session =>
      val tpe = session.check(pi("a", sort(u))(_ => sort(v)), Env.empty)
      assertEquals(Readback.readback(tpe), sort(Level.imax(u.succ, v.succ)))
    }
  }

  test("Let: a value must have the declared type, and the let is not free in the type of the whole") {
    assertEquals(typeOf(let("x", nat, natural(2))(x => equality(nat, x, x))), prop)
    val mismatch = Expr.Let(name("x"), nat, const("Bool.true"), Expr.BVar(0))
    assert(rejection(mismatch).isInstanceOf[KernelError.LetTypeMismatch])
    // let y := 2; (fun (h : P (y ^ 10)) => h) (eagerReduce p₁₀₂₄): the argument is compared eagerly,
    // and the type of the whole is closed, so it reduces to P 1024 without eager reduction.
    def proof(eager: Boolean): Expr = let("y", nat, natural(2)) { y =>
      val argument = const("p₁₀₂₄")
      val supplied = if eager then const("eagerReduce", Level.Zero)(const("P")(natural(1024)), argument) else argument
      lambda("h", const("P")(const("Nat.pow")(y, natural(10))))(h => h)(supplied)
    }
    TestSession.run(context) { session =>
      val claim = session.evaluate(const("P")(natural(1024)), Env.empty)
      assert(session.isDefEq(session.check(proof(eager = true), Env.empty), claim))
    }
    assert(rejection(proof(eager = false)).isInstanceOf[KernelError.ArgumentTypeMismatch])
  }

  test("Lit: a literal has its type, within the configured bound") {
    assertEquals(typeOf(natural(5)), nat)
    assertEquals(typeOf(string("ab")), const("String"))
    val bounded = TestSession.run(context, config = KernelConfig.of(1).get)(_.check(natural(300), Env.empty))
    assert(bounded match {
      case Result.Err(error) => error.isResourceLimit
      case Result.Ok(_) => false
    })
  }

  test("Proj: a field has the constructor's field type, and no data is taken out of a proof") {
    assertEquals(typeOf(Expr.Projection(name("Prod"), 1, const("p"))), nat)
    assertEquals(typeOf(Expr.Projection(name("Box"), 1, const("box"))), truth)
    def reason(projection: Expr): ProjectionError = rejection(projection) match {
      case KernelError.InvalidProjection(_, reason) => reason
      case other => fail(s"unexpected error $other")
    }
    assertEquals(reason(Expr.Projection(name("Prod"), 2, const("p"))), ProjectionError.FieldIndexOutOfRange(2))
    assertEquals(
      reason(Expr.Projection(name("Bool"), 0, const("p"))),
      ProjectionError.StructureMismatch(name("Bool"), name("Prod"))
    )
    assert(reason(Expr.Projection(name("Nat"), 0, zero)).isInstanceOf[ProjectionError.NotAStructure])
    assertEquals(reason(Expr.Projection(name("Box"), 0, const("box"))), ProjectionError.DataFromProposition(0))
  }

  test("the type of a value is that of the term it stands for; a thunk's is found without forcing it") {
    TestSession.run(context) { session =>
      def typeOfValue(term: Expr): Expr = Readback.readback(session.typeOfValue(session.evaluate(term, Env.empty)))
      assertEquals(typeOfValue(lambda("x", nat)(succ)), arrow(nat, nat))
      assertEquals(typeOfValue(arrow(nat, prop)), type0)
      assertEquals(typeOfValue(Expr.Projection(name("Prod"), 0, const("p"))), nat)
      assertEquals(typeOfValue(const("f")(zero)), nat)
      // Forcing and normalizing this argument would exceed the literal bound; its type needs neither.
      val huge = session.delay(const("Nat.pow")(natural(2), natural(BigInt(10).pow(18))), Env.empty)
      assertEquals(Readback.readback(session.typeOf(huge)), nat)
      assert(session.isProposition(session.evaluate(equality(nat, zero, zero), Env.empty)))
      assert(!session.isProposition(session.evaluate(nat, Env.empty)))
    }
  }

  test("conversion on values decides definitional equality") {
    assert(convertible(add(natural(2), natural(2)), natural(4)))
    assert(!convertible(natural(3), natural(4)))
  }

  test("every binder opened is a local of the declaration's supply") {
    val locals = LocalSupply()
    val before = locals.fresh(name("before"), nat, BinderInfo.Default).id.value
    assert(checked(lambda("x", nat)(x => lambda("y", nat)(_ => x)), locals = locals).isOk)
    val after = locals.fresh(name("after"), nat, BinderInfo.Default).id.value
    assert(after - before > 2, clue((before, after)))
  }
}
