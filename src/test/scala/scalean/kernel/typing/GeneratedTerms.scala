package scalean.kernel.typing

import org.scalacheck.Gen

import scalean.kernel.Prelude.*
import scalean.kernel.TermSyntax.*
import scalean.kernel.TestKernel
import scalean.kernel.environment.{
  ConstantInfo,
  ConstantVal,
  Declaration,
  DefinitionSafety,
  Environment,
  ReducibilityHints
}
import scalean.kernel.term.{BinderInfo, Expr, Level, Local, LocalSupply}

/**
 * Generated well-typed terms over a small context. The terms combine β-redexes, `let`, glued
 * definitions, literal arithmetic, recursors (including K-like reduction and structure η),
 * quotients and projections, over a free local `x` and a `let`-bound local `y`. Every local is
 * one of `supply`, the supply sessions on these terms must open their binders with. Pairs of terms
 * exercise definitional equality.
 */
final class GeneratedTerms {
  val supply = LocalSupply()
  private val free = supply.fresh(name("x"), nat, BinderInfo.Default)
  private val defined = supply.freshLet(name("y"), nat, natural(3))
  private val relation = const("r")
  private val pairType = prod(nat, nat)
  private val box = const("Box")

  val context: Environment = List(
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
    theorem("zeroRefl", equality(nat, zero, zero), refl(nat, zero)),
    inductive(Nil, 0, inductiveType("Box", prop, "Box.intro" -> pi("n", nat)(_ => arrow(const("True"), box)))),
    axiom("box", box),
    axiom("token", const("PUnit", one)),
    Declaration.AxiomDeclaration(ConstantInfo.Axiom(ConstantVal(name("hazard"), Nil, nat), isUnsafe = true)),
    Declaration.DefinitionDeclaration(ConstantInfo.Definition(
      ConstantVal(name("looping"), Nil, nat),
      natural(0),
      ReducibilityHints.Opaque,
      DefinitionSafety.Partial,
      List(name("looping"))
    ))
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

  /** Well-typed terms, closed except for the free local `x` and the `let`-bound local `y`. */
  val terms: Gen[Expr] = for {
    shape <- Gen.oneOf(Shape.values.toIndexedSeq)
    depth <- Gen.choose(0, 4)
    generated <- term(shape, depth, Vector.empty)
  } yield generated

  /** Pairs for the rules that need no generated term. */
  private val rules: Gen[(Expr, Expr)] = {
    val proofs = Gen.oneOf(const("e"), refl(nat, zero), const("zeroRefl"))
    val numerals = for {
      (number, offset) <- Gen.zip(Gen.choose(0, 40), Gen.choose(0, 3))
      left <- Gen.choose(0, number)
      right <- Gen.oneOf(
        (1 to offset).foldLeft(natural((number - offset).max(0)))((term, _) => succ(term)),
        add(natural(left), natural(number - left)),
        mul(natural(left), natural(2))
      )
    } yield (natural(number), right)
    val strings = for {
      text <- Gen.oneOf("", "a", "ab", "λ")
      other <- Gen.oneOf(text, text + "c")
    } yield {
      val characters = other.codePoints().toArray.toList.map(character)
      (string(text), const("String.ofList")(listOf(const("Char"), characters*)))
    }
    val binders = Gen.oneOf(
      (lambda("a", nat)(succ), lambda("b", nat)(succ)),
      (lambda("a", nat)(succ), lambda("a", nat)(a => add(a, natural(1)))),
      (lambda("a", nat)(succ), lambda("a", bool)(_ => natural(1))),
      (arrow(nat, nat), pi("n", nat)(_ => nat)),
      (arrow(nat, nat), arrow(nat, bool)),
      (pi("n", nat)(n => equality(nat, n, n)), pi("m", nat)(m => equality(nat, add(m, zero), m)))
    )
    Gen.oneOf(
      Gen.zip(proofs, proofs),
      numerals,
      strings,
      binders,
      Gen.const((const("box"), const("Box.intro")(natural(0), const("True.intro")))),
      Gen.const((const("token"), const("PUnit.unit", one))),
      Gen.const((sort(Level.Max(one, Level.Zero)), type0)),
      Gen.const((sort(Level.Max(one, one.succ)), type0)),
      Gen.const((free.toExpr, defined.toExpr)),
      Gen.const((defined.toExpr, natural(3))),
      Gen.const((const("Nat.beq")(defined.toExpr, natural(3)), const("Bool.true")))
    )
  }

  /**
   * Pairs of well-typed terms to compare. Most are two terms of one type, generated independently
   * and mostly unequal, or a term and a variant made from it by a rule of definitional equality (β,
   * ζ, η, structure η, unfolding); the others are literals against successors and sums, proofs of
   * one proposition, unit-like values, string literals against their constructor form, sorts at
   * equivalent levels, and binders.
   */
  val pairs: Gen[(Expr, Expr)] = {
    val independent = for {
      shape <- Gen.oneOf(Shape.values.toIndexedSeq)
      (leftDepth, rightDepth) <- Gen.zip(Gen.choose(0, 3), Gen.choose(0, 3))
      left <- term(shape, leftDepth, Vector.empty)
      right <- term(shape, rightDepth, Vector.empty)
    } yield (left, right)
    val related = for {
      shape <- Gen.oneOf(Shape.values.toIndexedSeq)
      depth <- Gen.choose(0, 3)
      original <- term(shape, depth, Vector.empty)
      variant <- variantOf(original, shape, depth)
    } yield (original, variant)
    Gen.frequency(3 -> independent, 4 -> related, 2 -> rules)
  }

  /** A term made from a closed `original` of `shape` by a rule of definitional equality, or by applying a function to it. */
  private def variantOf(original: Expr, shape: Shape, depth: Int): Gen[Expr] = {
    val bound = for {
      boundShape <- Gen.oneOf(Shape.values.toIndexedSeq)
      value <- term(boundShape, depth, Vector.empty)
      redex <- Gen.oneOf(
        Expr.App(Expr.Lambda(name("v"), typeOf(boundShape), original, BinderInfo.Default), value),
        Expr.Let(name("v"), typeOf(boundShape), value, original)
      )
    } yield redex
    val specific: Vector[Gen[Expr]] = shape match {
      case Shape.Number => {
        Vector(
          Gen.const(add(original, zero)),
          Gen.const(const("double")(original)),
          Gen.const(add(original, original)),
          Gen.const(succ(original))
        )
      }
      case Shape.Truth => Vector(Gen.const(const("Nat.beq")(zero, zero)))
      case Shape.Pair => {
        Vector(
          Gen.const(pairOf(Expr.Projection(name("Prod"), 0, original), Expr.Projection(name("Prod"), 1, original))),
          Gen.const(const("swap")(const("swap")(original))),
          Gen.const(const("swap")(original))
        )
      }
      case Shape.Function => {
        Vector(
          Gen.const(Expr.Lambda(name("v"), nat, Expr.App(original, Expr.BVar(0)), BinderInfo.Default)),
          Gen.const(lambda("n", nat)(n => const("double")(original(n))))
        )
      }
    }
    Gen.oneOf(bound +: specific).flatMap(identity)
  }

  /**
   * One fault of a kind the checker reports, in a term that is well typed elsewhere: an argument
   * of the wrong type, a non-function applied, a non-type as a binder domain, a `let` value of the
   * wrong type, a constant that is unknown, given the wrong number of levels, an undeclared level,
   * or unsafe or partial; a loose bound variable; or an invalid projection.
   */
  private val faults: Gen[Expr] = {
    def of(shape: Shape): Gen[Expr] = Gen.lzy(term(shape, 1, Vector.empty))
    Gen.oneOf(
      of(Shape.Truth).map(succ),
      Gen.zip(of(Shape.Number), of(Shape.Pair)).map((n, pair) => add(n, pair)),
      of(Shape.Pair).map(const("f")(_)),
      Gen.zip(of(Shape.Number), of(Shape.Number)).map((function, argument) => function(argument)),
      of(Shape.Number).map(domain => Expr.Lambda(name("v"), domain, Expr.BVar(0), BinderInfo.Default)),
      of(Shape.Number).map(domain => Expr.Pi(name("v"), domain, nat, BinderInfo.Default)),
      Gen.zip(of(Shape.Truth), of(Shape.Number)).map((value, body) => Expr.Let(name("v"), nat, value, body)),
      Gen.const(const("Missing")),
      Gen.const(const("double", one)),
      Gen.const(sort(param("w"))),
      Gen.const(const("hazard")),
      Gen.const(const("looping")),
      Gen.const(succ(Expr.BVar(5))),
      of(Shape.Pair).map(Expr.Projection(name("Prod"), 2, _)),
      of(Shape.Number).map(Expr.Projection(name("Nat"), 0, _)),
      of(Shape.Function).map(Expr.Projection(name("Prod"), 0, _)),
      of(Shape.Pair).map(Expr.Projection(name("Bool"), 0, _)),
      Gen.const(Expr.Projection(name("Box"), 0, const("box")))
    )
  }

  /** Terms with one fault, reached under binders, in a `let` or as an argument. */
  val illTyped: Gen[Expr] = for {
    fault <- faults
    context <- Gen.oneOf(0, 1, 2, 3)
    number <- term(Shape.Number, 1, Vector.empty)
  } yield context match {
    case 0 => fault
    case 1 => Expr.App(Expr.Lambda(name("v"), nat, fault, BinderInfo.Default), number)
    case 2 => Expr.Let(name("v"), nat, number, fault)
    case _ => Expr.applications(const("Prod.mk", Level.Zero, Level.Zero), List(nat, nat, number, fault))
  }
}
