package scalean.kernel.semantic

import munit.FunSuite

import scalean.kernel.Prelude.*
import scalean.kernel.TermSyntax.*
import scalean.kernel.term.{BinderInfo, Expr, LocalSupply}
import scalean.kernel.typing.TestSession

/** Alpha-equivalence of the terms thunks and values stand for, and instantiations as keys. */
final class SyntacticEqualitySuite extends FunSuite {
  private val function = const("Nat.succ")

  test("occurrences of one term over the same entries are one key, at any de Bruijn index") {
    TestSession.run(environment) { session =>
      val x =
        session.referenceTo(session.freshVariable(name("x"), session.delay(nat, Env.empty), BinderInfo.Default))
      val y = session.delay(zero, Env.empty)
      val (inner, outer) = (Env.empty :+ Entry.Untyped(x), Env.empty :+ Entry.Untyped(x) :+ Entry.Untyped(y))
      val (shallow, deep) = (Occurrence.of(function(Expr.BVar(0)), inner), Occurrence.of(function(Expr.BVar(1)), outer))
      assertEquals(shallow, deep)
      assertEquals(shallow.hashCode, deep.hashCode)
      assert(session.delay(function(Expr.BVar(0)), inner) eq session.delay(function(Expr.BVar(1)), outer))
      assertNotEquals(Occurrence.of(function(Expr.BVar(0)), outer), shallow)
      val swapped = (const("Nat.add")(Expr.BVar(0), Expr.BVar(1)), const("Nat.add")(Expr.BVar(1), Expr.BVar(0)))
      assertNotEquals(Occurrence.of(swapped._1, outer), Occurrence.of(swapped._2, outer))
    }
  }

  test("a term over an environment equals the term it instantiates to, at any de Bruijn index") {
    TestSession.run(environment) { session =>
      import session.given
      val x = session.referenceTo(session.freshVariable(name("x"), session.delay(nat, Env.empty), BinderInfo.Default))
      val y = session.delay(zero, Env.empty)
      val (inner, outer) = (Env.empty :+ Entry.Untyped(x), Env.empty :+ Entry.Untyped(y) :+ Entry.Untyped(x))
      val pair = (function(Expr.BVar(0)), const("Nat.add")(Expr.BVar(1), Expr.BVar(0)))
      // `succ #0` over [x] against `succ x` built as a value, and `#1 + #0` over [y, x] against `0 + x`.
      val built = Thunk.ready(Value.Applied(Head.Constant(name("Nat.succ"), Nil), Vector(x)))
      assert(SyntacticEquality.equal(session.delay(pair._1, inner), built))
      val sum = Thunk.ready(Value.Applied(Head.Constant(name("Nat.add"), Nil), Vector(y, x)))
      assert(SyntacticEquality.equal(session.delay(pair._2, outer), sum))
      assert(!SyntacticEquality.equal(session.delay(pair._2, inner :+ Entry.Untyped(y)), sum))
    }
  }

  test("a bound variable stands for its entry's term, and a value for the term it was built as") {
    TestSession.run(environment) { session =>
      val env = Env.empty :+ Entry.Untyped(session.delay(succ(zero), Env.empty))
      val term = Thunk.ready(session.evaluate(function(succ(zero)), Env.empty))
      assert(SyntacticEquality.equal(session.delay(function(Expr.BVar(0)), env), term))
      assert(!SyntacticEquality.equal(
        session.delay(function(Expr.BVar(0)), env),
        Thunk.ready(session.evaluate(succ(zero), Env.empty))
      ))
    }
  }

  test("binders are compared under the binders of the comparison, ignoring names") {
    TestSession.run(environment) { session =>
      val (left, right) =
        (session.evaluate(lambda("a", nat)(a => a), Env.empty), session.evaluate(lambda("b", nat)(b => b), Env.empty))
      assert(SyntacticEquality.equal(left, right))
      assertEquals(left.structuralHash, right.structuralHash)
      assert(!SyntacticEquality.equal(left, session.evaluate(lambda("a", nat)(_ => zero), Env.empty)))
    }
  }

  test("a let-bound variable stands for itself, not for its value") {
    val locals = LocalSupply()
    val y = locals.freshLet(name("y"), nat, zero)
    TestSession.run(environment, locals) { session =>
      assert(SyntacticEquality.equal(session.delay(y.toExpr, Env.empty), session.delay(y.toExpr, Env.empty)))
      assert(!SyntacticEquality.equal(session.delay(y.toExpr, Env.empty), session.delay(zero, Env.empty)))
    }
  }
}
