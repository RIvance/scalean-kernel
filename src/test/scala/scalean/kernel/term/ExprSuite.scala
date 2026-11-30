package scalean.kernel.term

import scala.collection.immutable.BitSet

import munit.FunSuite

final class ExprSuite extends FunSuite {
  private val nat = Expr.Const(Name.of("Nat"), Nil)
  private val supply = LocalSupply()

  private def local(name: String, tpe: Expr): Local = supply.fresh(Name.of(name), tpe, BinderInfo.Default)

  private def natural(value: Long): Expr = Expr.Lit(Literal.NatValue(Natural.fromLong(value).get))

  test("equality is alpha-equivalence: binder names and binder information are ignored") {
    val first = Expr.Lambda(Name.of("x"), nat, Expr.BVar(0), BinderInfo.Default)
    val second = Expr.Lambda(Name.of("y"), nat, Expr.BVar(0), BinderInfo.Implicit)
    assertEquals(first, second)
    assertEquals(first.hashCode, second.hashCode)
    assertNotEquals(first, Expr.Pi(Name.of("x"), nat, Expr.BVar(0), BinderInfo.Default))
    assertNotEquals(first, Expr.Lambda(Name.of("x"), nat, Expr.BVar(1), BinderInfo.Default))
  }

  test("locals are equal exactly when their ids are") {
    val x = local("x", nat)
    assertEquals(x.toExpr, Expr.FVar(x.copy(name = Name.of("renamed"))))
    assertNotEquals(x.toExpr, local("x", nat).toExpr)
  }

  test("loose bound variable ranges account for binders") {
    val body = Expr.App(Expr.BVar(0), Expr.BVar(2))
    assertEquals(body.looseBVarRange, 3)
    assertEquals(Expr.Lambda(Name.of("x"), nat, body, BinderInfo.Default).looseBVarRange, 2)
    assert(Expr.Lambda(Name.of("x"), nat, body, BinderInfo.Default).hasLooseBVar(1))
    assert(!Expr.Lambda(Name.of("x"), nat, body, BinderInfo.Default).hasLooseBVar(0))
  }

  test("loose bound variables are counted outside binders, and closed terms share the empty set") {
    val body = Expr.App(Expr.BVar(0), Expr.BVar(2))
    assertEquals(body.looseBVars, BitSet(0, 2))
    assertEquals(Expr.Lambda(Name.of("x"), nat, body, BinderInfo.Default).looseBVars, BitSet(1))
    assert(Expr.Lambda(Name.of("x"), nat, Expr.App(Expr.BVar(0), nat), BinderInfo.Default).looseBVars eq BitSet.empty)
    assert(Expr.App(body, Expr.BVar(2)).looseBVars eq body.looseBVars)
  }

  test("the properties of a long spine are computed as it is built, without recursion") {
    def spine(argument: Expr): Expr = (1 to 1_000_000).foldLeft(nat)((term, _) => Expr.App(term, argument))
    val open = spine(Expr.BVar(0))
    assertEquals((open.looseBVarRange, open.looseBVars, open.hasFreeVariables), (1, BitSet(0), false))
    assertEquals(open.hashCode, spine(Expr.BVar(0)).hashCode)
    assertEquals(open.shapeHash, spine(Expr.BVar(1)).shapeHash)
    assertNotEquals(open.structuralHash, spine(Expr.BVar(1)).structuralHash)
  }

  test("abstracting locals and instantiating them back is the identity") {
    val x = local("x", nat)
    val y = local("y", nat)
    val term = Expr.applications(
      Expr.Const(Name.of("f"), Nil),
      List(x.toExpr, Expr.Lambda(Name.of("z"), nat, y.toExpr, BinderInfo.Default))
    )
    val abstracted = term.abstractOver(List(x, y))
    assert(!abstracted.hasFreeVariables)
    assertEquals(abstracted.instantiateReversed(Vector(x.toExpr, y.toExpr)), term)
  }

  test("instantiation lifts substituted terms under binders and lowers the remaining variables") {
    val body = Expr.Lambda(Name.of("z"), nat, Expr.App(Expr.BVar(1), Expr.BVar(2)), BinderInfo.Default)
    assertEquals(
      body.instantiateOne(Expr.BVar(5)),
      Expr.Lambda(Name.of("z"), nat, Expr.App(Expr.BVar(6), Expr.BVar(1)), BinderInfo.Default)
    )
  }

  test("closing let-bound locals produces lets, and unused ones can be dropped") {
    val x = supply.freshLet(Name.of("x"), nat, natural(1))
    assertEquals(Expr.pis(List(x), x.toExpr), Expr.Let(Name.of("x"), nat, natural(1), Expr.BVar(0)))
    assertEquals(Expr.bind(List(x), nat, BinderKind.Pi, dropUnusedLets = true), nat)
  }

  test("deeply shared terms are compared and transformed node by node") {
    val depth = 200
    def doubling(leaf: Expr): Expr = (1 to depth).foldLeft(leaf)((term, _) => Expr.App(term, term))
    val left = doubling(Expr.BVar(0))
    val right = doubling(Expr.BVar(0))
    assertEquals(left, right)
    assertNotEquals(left, doubling(Expr.BVar(1)))
    assertEquals(left.instantiateOne(nat), doubling(nat))
    assert(left.hasLooseBVar(0))
    assertEquals(left.toString.length, ExprPrinter.diagnosticLength + 1)
  }

  test("type annotations are removed at the head") {
    val annotated = Expr.App(
      Expr.Const(KnownNames.outParam, Nil),
      Expr.applications(Expr.Const(KnownNames.optParam, Nil), List(nat, natural(0)))
    )
    assertEquals(annotated.consumeTypeAnnotations, nat)
    assertEquals(Expr.App(Expr.Const(KnownNames.semiOutParam, Nil), nat).consumeTypeAnnotations, nat)
  }

  test("literals have constructor forms") {
    assertEquals(Literal.NatValue(Natural.zero).constructorForm, Expr.Const(KnownNames.natZero, Nil))
    assertEquals(
      Literal.NatValue(Natural.one).constructorForm,
      Expr.App(Expr.Const(KnownNames.natSucc, Nil), natural(0))
    )
    val codePoints = Literal.StringValue("é😀").constructorForm.toString
    assert(codePoints.contains("233") && codePoints.contains("128512"), codePoints)
  }

  test("a search reports each shared node once, in the order of first occurrence") {
    val leaf = Expr.Const(Name.of("leaf"), Nil)
    val shared = (1 to 64).foldLeft(leaf)((term, _) => Expr.App(term, term))
    val findings = shared.collect { (subterm, _) =>
      if subterm.isConstantOf(Name.of("leaf")) then Search.Found(subterm) else Search.Descend
    }
    assertEquals(findings, Vector(leaf))
  }
}
