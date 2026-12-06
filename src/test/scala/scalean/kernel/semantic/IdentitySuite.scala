package scalean.kernel.semantic

import munit.{FunSuite, Location}

import scalean.kernel.Prelude.*
import scalean.kernel.TermSyntax.*
import scalean.kernel.term.{Expr, LocalSupply}
import scalean.kernel.typing.{Session, TestSession}
import scalean.util.Result

/** Identity of the terms thunks and values stand for, through their nodes. */
final class IdentitySuite extends FunSuite {
  private def inSession[T](locals: LocalSupply = LocalSupply())(operation: Session => T)(using Location): T = {
    TestSession.run(environment, locals)(operation) match {
      case Result.Ok(result) => result
      case Result.Err(error) => fail(s"the session failed: $error")
    }
  }

  test("a compiled term and a value built from its parts are the same term") {
    inSession() { session =>
      import session.given
      val (left, right) = (session.thunkOf(add(zero, succ(zero))), session.thunkOf(succ(zero)))
      // `0 + succ 0` as one program, against `Nat.add` applied, as a spine, to thunks of other programs.
      val built = Thunk.ready(Value.Applied(Head.Constant(name("Nat.add"), Nil), Vector(session.thunkOf(zero), right)))
      assert(left.same(built))
      assertEquals(left.hash, built.hash)
      val other = Thunk.ready(Value.Applied(Head.Constant(name("Nat.add"), Nil), Vector(right, session.thunkOf(zero))))
      assert(!left.same(other))
    }
  }

  test("a thunk stands for its unreduced term, not for its value") {
    inSession() { session =>
      val (redex, reduct) = (session.thunkOf(lambda("x", nat)(x => x)(zero)), session.thunkOf(zero))
      assert(redex.force.same(reduct.force))
      assert(!redex.same(reduct))
    }
  }

  test("binders are compared ignoring names, and bodies of different programs at one fresh variable") {
    inSession() { session =>
      val (left, right) = (session.thunkOf(lambda("a", nat)(a => a)), session.thunkOf(lambda("b", nat)(b => b)))
      assert(left.same(right))
      assertEquals(left.hash, right.hash)
      val (first, second) = (
        session.thunkOf(lambda("x", nat)(x => lambda("y", nat)(_ => x))),
        session.thunkOf(lambda("x", nat)(_ => lambda("y", nat)(y => y)))
      )
      assert(!first.same(second))
      assertNotEquals(first.hash, second.hash)
      assertEquals(Vector(left, first, second).map(_.hash), Vector(left, first, second).map(_.term.structuralHash))
    }
  }

  test("closures of one abstraction are the same when their captures are") {
    inSession() { session =>
      val adder = session.thunkOf(lambda("x", nat)(x => lambda("y", nat)(y => add(x, y))))
      def applied(argument: Expr): Value = session.apply(adder.force, session.thunkOf(argument))
      val (one, again, two) = (applied(natural(1)), applied(natural(1)), applied(natural(2)))
      assert(one ne again)
      assert(one.same(again))
      assert(!one.same(two))
    }
  }

  test("a let-bound variable stands for itself, not for its value") {
    val locals = LocalSupply()
    val y = locals.freshLet(name("y"), nat, zero)
    inSession(locals) { session =>
      assert(session.thunkOf(y.toExpr).same(session.thunkOf(y.toExpr)))
      assert(!session.thunkOf(y.toExpr).same(session.thunkOf(zero)))
    }
  }

  test("two DAGs are compared once per pair of shared nodes, not once per path") {
    // 2^depth paths, depth nodes: compared path by path, this would not end.
    val depth = 64
    val dag = (1 to depth).foldLeft(zero)((term, _) => add(term, term))
    inSession() { session =>
      val (left, right) = (session.thunkOf(dag), session.thunkOf(dag))
      assert(left ne right)
      assert(left.same(right))
    }
  }
}
