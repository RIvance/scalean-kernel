package scalean.kernel.typing

import java.lang.ref.{Reference, WeakReference}

import munit.{FunSuite, Location}

import scalean.kernel.Prelude.*
import scalean.kernel.Reachability.released
import scalean.kernel.TermSyntax.*
import scalean.kernel.TestKernel
import scalean.kernel.contract.{KernelConfig, KernelError}
import scalean.kernel.environment.{
  ConstantInfo,
  ConstantVal,
  Declaration,
  DefinitionSafety,
  Environment,
  ReducibilityHints
}
import scalean.kernel.semantic.{Head, TermPairs, Thunk, Value}
import scalean.kernel.term.{BinderInfo, Expr, Level, LocalSupply}
import scalean.util.Result

/** Definitional equality on values, rule by rule, in the order of the reference's `is_def_eq_core`. */
final class ValueConversionSuite extends FunSuite {
  private val (function, pair) = (const("f"), const("p"))
  private val power = const("Nat.pow")
  private val huge = power(natural(2), power(natural(10), natural(18)))

  private def regular(dotted: String, tpe: Expr, value: Expr, height: Int): Declaration = {
    Declaration.DefinitionDeclaration(ConstantInfo.Definition(
      ConstantVal(name(dotted), Nil, tpe),
      value,
      ReducibilityHints.Regular(height),
      DefinitionSafety.Safe,
      List(name(dotted))
    ))
  }

  private val context: Environment = List(
    axiom("f", arrow(nat, nat)),
    axiom("p", prod(nat, nat)),
    axiom("P", prop),
    axiom("Q", prop),
    axiom("h₁", const("P")),
    axiom("h₂", const("P")),
    axiom("q", const("Q")),
    axiom("e", equality(nat, zero, zero)),
    axiom("token", const("PUnit", one)),
    axiom("other", const("PUnit", one)),
    axiom("Nat.pow", arrow(nat, arrow(nat, nat))),
    axiom("Nat.beq", arrow(nat, arrow(nat, bool))),
    regular("constant", arrow(nat, nat), lambda("n", nat)(_ => zero), 1),
    regular("heavy", arrow(nat, nat), lambda("n", nat)(n => add(huge, n)), 1),
    regular("bomb", nat, huge, 1),
    regular("alias", nat, const("bomb"), 2),
    regular(
      "swap",
      arrow(prod(nat, nat), prod(nat, nat)),
      lambda("q", prod(nat, nat))(q =>
        pairOf(Expr.Projection(name("Prod"), 1, q), Expr.Projection(name("Prod"), 0, q))
      ),
      1
    )
  ).foldLeft(environment)(TestKernel.admit)

  private def pairOf(first: Expr, second: Expr): Expr = {
    const("Prod.mk", Level.Zero, Level.Zero)(nat, nat, first, second)
  }

  private def first(structure: Expr): Expr = Expr.Projection(name("Prod"), 0, structure)

  private def second(structure: Expr): Expr = Expr.Projection(name("Prod"), 1, structure)

  /** The session's verdict on two terms, closed but for the locals of `locals`. */
  private def verdict(
    left: Expr,
    right: Expr,
    mode: ConversionMode = ConversionMode.Standard,
    locals: LocalSupply = LocalSupply()
  ): Result[Boolean, KernelError] = {
    TestSession.run(context, locals, List(name("u"))) { session =>
      session.convertible(session.thunkOf(left).force, session.thunkOf(right).force, mode)
    }
  }

  private def convertible(left: Expr, right: Expr, mode: ConversionMode = ConversionMode.Standard)(using
    Location
  ): Boolean = {
    verdict(left, right, mode) match {
      case Result.Ok(equal) => {
        assertEquals(verdict(right, left, mode), Result.Ok(equal), "conversion is symmetric here")
        equal
      }
      case Result.Err(error) => fail(s"conversion failed: $error")
    }
  }

  test("quick check: the same term is equal without forcing it, however its value was built") {
    // Forcing this term reduces a recursor whose major premise is a literal beyond the configured bound.
    val (motive, step, major) =
      (lambda("n", nat)(_ => nat), lambda("n", nat)(_ => lambda("r", nat)(r => r)), add(huge, zero))
    val term = const("Nat.rec", one)(motive, zero, step, major)
    val forced = TestSession.run(context)(session => session.thunkOf(term).force)
    assert(forced match {
      case Result.Err(error) => error.isResourceLimit
      case Result.Ok(_) => false
    })
    val compared = TestSession.run(context) { session =>
      import session.given
      // The same recursor application as one program, and as a value built from parts compiled apart.
      val parts = Vector(motive, zero, step, major).map(session.thunkOf)
      val built = Thunk.ready(Value.Applied(Head.Constant(name("Nat.rec"), List(one)), parts))
      def applied(argument: Thunk) = Value.Applied(Head.Constant(name("f"), Nil), Vector(argument))
      session.isDefEq(applied(session.thunkOf(term)), applied(built))
    }
    assertEquals(compared, Result.Ok(true))
  }

  test("a pair of terms is found for the terms of any thunks that stand for them, in either order") {
    val found = TestSession.run(context) { session =>
      import session.given
      val pairs = TermPairs()
      val (one, seven) = (session.thunkOf(succ(zero)), session.thunkOf(natural(7)))
      pairs.add(one.term, seven.term)
      // The same terms, as values built from their parts rather than compiled together.
      val builtOne = Thunk.ready(Value.Applied(Head.Constant(name("Nat.succ"), Nil), Vector(session.thunkOf(zero))))
      val builtSeven = Thunk.ready(Value.Lit(seven.term match {
        case Expr.Lit(literal) => literal
        case other => fail(s"7 is compiled to $other")
      }))
      (
        pairs.contains(builtSeven.term, builtOne.term),
        pairs.contains(one.term, one.term),
        pairs.contains(seven.term, seven.term)
      )
    }
    assertEquals(found, Result.Ok((true, false, false)))
  }

  test("a session remembers proven equalities by term without keeping the values compared") {
    // Each `swap (n, 0)` unfolds to a pair made for it, compared with `(0, n)` field by field.
    val count = 32
    TestSession.resultOf(context) { session =>
      val compared = (1 to count).flatMap { index =>
        val left = session.thunkOf(const("swap")(pairOf(natural(index), zero))).force
        val right = session.thunkOf(pairOf(zero, natural(index))).force
        assert(session.isDefEq(left, right))
        Vector(WeakReference(left), WeakReference(right))
      }
      assert(released(compared*), "the session keeps no value of a comparison it has finished")
      Reference.reachabilityFence(session)
    }
  }

  test("quick check: binders are compared binder by binder, ignoring names, at one fresh variable") {
    assert(convertible(lambda("a", nat)(succ), lambda("b", nat)(succ)))
    assert(convertible(lambda("a", nat)(succ), lambda("b", nat)(b => add(b, natural(1)))))
    assert(!convertible(lambda("a", nat)(_ => zero), lambda("a", bool)(_ => zero)))
    assert(convertible(pi("n", nat)(n => equality(nat, n, n)), pi("m", nat)(m => equality(nat, add(m, zero), m))))
    assert(!convertible(arrow(nat, nat), arrow(nat, bool)))
  }

  test("quick check: sorts at equivalent levels, and literals by value") {
    assert(convertible(sort(Level.Max(one, Level.Zero)), type0))
    assert(convertible(sort(Level.Max(u, u)), sort(u)))
    assert(!convertible(sort(Level.Max(one, one.succ)), type0))
    assert(convertible(natural(3), natural(3)))
    assert(!convertible(natural(3), natural(4)))
    assert(!convertible(string("a"), string("b")))
  }

  test("Bool.true reflection applies to terms without free variables, or in eager mode") {
    val locals = LocalSupply()
    val y = locals.freshLet(name("y"), nat, natural(2))
    val test = const("Nat.beq")(y.toExpr, natural(2))
    assertEquals(verdict(const("Nat.beq")(natural(2), natural(2)), const("Bool.true")), Result.Ok(true))
    assertEquals(verdict(test, const("Bool.true"), locals = locals), Result.Ok(false))
    assertEquals(verdict(test, const("Bool.true"), ConversionMode.Eager, locals), Result.Ok(true))
  }

  test("proof irrelevance: proofs of one proposition are equal, proofs of different ones are not") {
    assert(convertible(const("h₁"), const("h₂")))
    assert(convertible(const("e"), refl(nat, zero)))
    assert(!convertible(const("h₁"), const("q")))
  }

  test("lazy δ: the definition of greater height unfolds first") {
    // Unfolding `bomb` first would compute a literal beyond the configured bound.
    assert(convertible(const("alias"), const("bomb")))
  }

  test("lazy δ: two applications of one regular definition compare their arguments before unfolding") {
    // Unfolding `heavy` would compute a literal beyond the configured bound.
    assert(convertible(const("heavy")(natural(4)), const("heavy")(add(natural(2), natural(2)))))
  }

  test("lazy δ: when the arguments differ, both sides unfold, and the failure is remembered") {
    TestSession.run(context) { session =>
      val (left, right) = (const("constant")(natural(1)), const("constant")(natural(2)))
      def compared = session.isDefEq(session.thunkOf(left).force, session.thunkOf(right).force)
      assert(compared)
      assert(compared)
    }
  }

  test("Nat: zero and successors as offsets, literal arithmetic on closed terms only, unless eager") {
    val locals = LocalSupply()
    val (x, y) = (locals.fresh(name("x"), nat, BinderInfo.Default), locals.freshLet(name("y"), nat, natural(2)))
    assert(convertible(natural(5), succ(natural(4))))
    assert(convertible(succ(succ(zero)), natural(2)))
    assert(convertible(add(natural(2), natural(2)), natural(4)))
    assert(convertible(power(natural(2), natural(10)), natural(1024)))
    assertEquals(verdict(succ(x.toExpr), succ(x.toExpr), locals = locals), Result.Ok(true))
    assertEquals(verdict(succ(x.toExpr), natural(1), locals = locals), Result.Ok(false))
    assertEquals(verdict(power(y.toExpr, natural(10)), natural(1024), locals = locals), Result.Ok(false))
    assertEquals(verdict(power(y.toExpr, natural(10)), natural(1024), ConversionMode.Eager, locals), Result.Ok(true))
  }

  test("eager mode reaches the comparisons a query makes, not those of evaluation") {
    val locals = LocalSupply()
    val y = locals.freshLet(name("y"), nat, natural(2))
    val tenth = power(y.toExpr, natural(10))
    assertEquals(verdict(function(tenth), function(natural(1024)), ConversionMode.Eager, locals), Result.Ok(true))
    // K-like reduction of `Eq.rec` on `h : y ^ 10 = 1024` compares `1024 ≡ y ^ 10` in standard mode, so the
    // recursor does not reduce, also within an eager query.
    val h = locals.fresh(name("h"), equality(nat, tenth, natural(1024)), BinderInfo.Default)
    val motive = lambda("b", nat)(b => lambda("e", equality(nat, tenth, b))(_ => nat))
    val cast = const("Eq.rec", one, one)(nat, tenth, motive, natural(7), natural(1024), h.toExpr)
    assertEquals(verdict(cast, natural(7), ConversionMode.Eager, locals), Result.Ok(false))
  }

  test("same heads: constants at equivalent levels, the same variable, projections of equal structures") {
    val locals = LocalSupply()
    val x = locals.fresh(name("x"), nat, BinderInfo.Default)
    assert(convertible(const("PUnit", Level.Max(one, Level.Zero)), const("PUnit", one)))
    assertEquals(verdict(x.toExpr, x.toExpr, locals = locals), Result.Ok(true))
    assert(convertible(first(const("swap")(const("swap")(pair))), first(pair)))
    assert(!convertible(first(pair), second(pair)))
  }

  test("projections reduce through δ of their structure before the remaining rules") {
    assert(convertible(second(const("swap")(pair)), first(pair)))
  }

  test("congruence: equal heads and pairwise equal arguments") {
    assert(convertible(function(add(natural(2), natural(2))), function(natural(4))))
    assert(!convertible(function(natural(1)), function(natural(2))))
  }

  test("η: a λ against a function is compared with the function's η-expansion, on either side") {
    assert(convertible(lambda("x", nat)(x => function(x)), function))
    assert(!convertible(lambda("x", nat)(x => function(succ(x))), function))
  }

  test("structure η: a value against a constructor application, field by field") {
    assert(convertible(pair, pairOf(first(pair), second(pair))))
    assert(!convertible(pair, pairOf(second(pair), first(pair))))
  }

  test("string literals against their constructor form") {
    def ofList(text: String) = const("String.ofList")(listOf(const("Char"), text.map(c => character(c.toInt))*))
    assert(convertible(string("ab"), ofList("ab")))
    assert(!convertible(string("ab"), ofList("abc")))
  }

  test("unit-like types: values of a structure without fields are equal when their types are") {
    assert(convertible(const("token"), const("other")))
    assert(convertible(const("token"), const("PUnit.unit", one)))
  }

  test("conversion keeps its bound: computing a literal beyond it fails the session") {
    val bounded = TestSession.run(context, config = KernelConfig.of(1).get) { session =>
      session.isDefEq(session.thunkOf(power(natural(2), natural(64))).force, session.thunkOf(zero).force)
    }
    assert(bounded match {
      case Result.Err(error) => error.isResourceLimit
      case Result.Ok(_) => false
    })
  }
}
