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
 * one of `supply`, the supply sessions on these terms must open their binders with. Each term comes
 * with what it must yield: its type, the error it is rejected with, or for a pair of terms, whether
 * they are convertible where a rule of definitional equality decides it.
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

  /** Well-typed terms, closed except for the free local `x` and the `let`-bound local `y`, with their types. */
  val terms: Gen[TypedTerm] = for {
    shape <- Gen.oneOf(Shape.values.toIndexedSeq)
    depth <- Gen.choose(0, 4)
    generated <- term(shape, depth, Vector.empty)
  } yield TypedTerm(generated, typeOf(shape))

  /** A pair of the numerals `n` and `succ (succ … m)`, a sum or a product, equal when their values are. */
  private val numerals: Gen[TermPair] = for {
    (number, offset) <- Gen.zip(Gen.choose(0, 40), Gen.choose(0, 3))
    left <- Gen.choose(0, number)
    (right, value) <- Gen.oneOf(
      (
        (1 to offset).foldLeft(natural((number - offset).max(0)))((term, _) => succ(term)),
        (number - offset).max(0) + offset
      ),
      (add(natural(left), natural(number - left)), number),
      (mul(natural(left), natural(2)), left * 2)
    )
  } yield TermPair(natural(number), right, Some(value == number))

  /** Pairs for the rules that need no generated term, with their answers. */
  private val rules: Gen[TermPair] = {
    val proofs = Gen.oneOf(const("e"), refl(nat, zero), const("zeroRefl"))
    val strings = for {
      text <- Gen.oneOf("", "a", "ab", "λ")
      other <- Gen.oneOf(text, text + "c")
    } yield {
      val characters = other.codePoints().toArray.toList.map(character)
      TermPair(string(text), const("String.ofList")(listOf(const("Char"), characters*)), Some(text == other))
    }
    val binders = Gen.oneOf(
      TermPair(lambda("a", nat)(succ), lambda("b", nat)(succ), Some(true)),
      TermPair(lambda("a", nat)(succ), lambda("a", nat)(a => add(a, natural(1))), Some(true)),
      TermPair(lambda("a", nat)(succ), lambda("a", bool)(_ => natural(1)), Some(false)),
      TermPair(arrow(nat, nat), pi("n", nat)(_ => nat), Some(true)),
      TermPair(arrow(nat, nat), arrow(nat, bool), Some(false)),
      TermPair(pi("n", nat)(n => equality(nat, n, n)), pi("m", nat)(m => equality(nat, add(m, zero), m)), Some(true))
    )
    Gen.oneOf(
      Gen.zip(proofs, proofs).map((left, right) => TermPair(left, right, Some(true))),
      numerals,
      strings,
      binders,
      Gen.const(TermPair(const("box"), const("Box.intro")(natural(0), const("True.intro")), Some(true))),
      Gen.const(TermPair(const("token"), const("PUnit.unit", one), Some(true))),
      Gen.const(TermPair(sort(Level.Max(one, Level.Zero)), type0, Some(true))),
      Gen.const(TermPair(sort(Level.Max(one, one.succ)), type0, Some(false))),
      Gen.const(TermPair(free.toExpr, defined.toExpr, Some(false))),
      Gen.const(TermPair(defined.toExpr, natural(3), Some(true))),
      Gen.const(TermPair(const("Nat.beq")(defined.toExpr, natural(3)), const("Bool.true"), Some(false)))
    )
  }

  /**
   * Pairs of well-typed terms to compare, with the answer where a rule decides it. Most are two
   * terms of one type, generated independently, or a term and a variant made from it by a rule of
   * definitional equality (β, ζ, η, structure η, unfolding); the others are literals against
   * successors and sums, proofs of one proposition, unit-like values, string literals against
   * their constructor form, sorts at equivalent levels, and binders.
   */
  val pairs: Gen[TermPair] = {
    val independent = for {
      shape <- Gen.oneOf(Shape.values.toIndexedSeq)
      (leftDepth, rightDepth) <- Gen.zip(Gen.choose(0, 3), Gen.choose(0, 3))
      left <- term(shape, leftDepth, Vector.empty)
      right <- term(shape, rightDepth, Vector.empty)
    } yield TermPair(left, right, None)
    val related = for {
      shape <- Gen.oneOf(Shape.values.toIndexedSeq)
      depth <- Gen.choose(0, 3)
      original <- term(shape, depth, Vector.empty)
      variant <- variantOf(original, shape, depth)
    } yield variant
    Gen.frequency(3 -> independent, 4 -> related, 2 -> rules)
  }

  /** A closed `original` of `shape` paired with a term made from it, convertible when a rule of definitional equality makes it so. */
  private def variantOf(original: Expr, shape: Shape, depth: Int): Gen[TermPair] = {
    val bound = for {
      boundShape <- Gen.oneOf(Shape.values.toIndexedSeq)
      value <- term(boundShape, depth, Vector.empty)
      redex <- Gen.oneOf(
        Expr.App(Expr.Lambda(name("v"), typeOf(boundShape), original, BinderInfo.Default), value),
        Expr.Let(name("v"), typeOf(boundShape), value, original)
      )
    } yield TermPair(original, redex, Some(true))
    def pair(variant: Expr, equal: Option[Boolean]): Gen[TermPair] = Gen.const(TermPair(original, variant, equal))
    val specific: Vector[Gen[TermPair]] = shape match {
      case Shape.Number => {
        Vector(
          pair(add(original, zero), Some(true)),
          pair(const("double")(original), None),
          pair(add(original, original), None),
          pair(succ(original), Some(false))
        )
      }
      case Shape.Truth => Vector(pair(const("Nat.beq")(zero, zero), None))
      case Shape.Pair => {
        Vector(
          pair(
            pairOf(Expr.Projection(name("Prod"), 0, original), Expr.Projection(name("Prod"), 1, original)),
            Some(true)
          ),
          pair(const("swap")(const("swap")(original)), Some(true)),
          pair(const("swap")(original), None)
        )
      }
      case Shape.Function => {
        Vector(
          pair(Expr.Lambda(name("v"), nat, Expr.App(original, Expr.BVar(0)), BinderInfo.Default), Some(true)),
          pair(lambda("n", nat)(n => const("double")(original(n))), None)
        )
      }
    }
    Gen.oneOf(bound +: specific).flatMap(identity)
  }

  /**
   * One fault of a kind the checker reports, in a term that is well typed elsewhere, with that kind:
   * an argument of the wrong type, a non-function applied, a non-type as a binder domain, a `let`
   * value of the wrong type, a constant that is unknown, given the wrong number of levels, an
   * undeclared level, or unsafe or partial; a loose bound variable; or an invalid projection.
   */
  private val faults: Gen[Fault] = {
    def of(shape: Shape): Gen[Expr] = Gen.lzy(term(shape, 1, Vector.empty))
    def projection(reason: String): String = s"InvalidProjection.$reason"
    Gen.oneOf(
      of(Shape.Truth).map(truth => Fault(succ(truth), "ArgumentTypeMismatch")),
      Gen.zip(of(Shape.Number), of(Shape.Pair)).map((n, pair) => Fault(add(n, pair), "ArgumentTypeMismatch")),
      of(Shape.Pair).map(pair => Fault(const("f")(pair), "ArgumentTypeMismatch")),
      Gen.zip(of(Shape.Number), of(Shape.Number)).map((function, argument) =>
        Fault(function(argument), "FunctionExpected")
      ),
      of(Shape.Number).map(domain =>
        Fault(Expr.Lambda(name("v"), domain, Expr.BVar(0), BinderInfo.Default), "SortExpected")
      ),
      of(Shape.Number).map(domain => Fault(Expr.Pi(name("v"), domain, nat, BinderInfo.Default), "SortExpected")),
      Gen.zip(of(Shape.Truth), of(Shape.Number)).map((value, body) =>
        Fault(Expr.Let(name("v"), nat, value, body), "LetTypeMismatch")
      ),
      Gen.const(Fault(const("Missing"), "UnknownConstant")),
      Gen.const(Fault(const("double", one), "LevelArityMismatch")),
      Gen.const(Fault(sort(param("w")), "UndeclaredLevelParameter")),
      Gen.const(Fault(const("hazard"), "UnsafeReference")),
      Gen.const(Fault(const("looping"), "PartialReference")),
      Gen.const(Fault(succ(Expr.BVar(5)), "LooseBoundVariable")),
      of(Shape.Pair).map(pair => Fault(Expr.Projection(name("Prod"), 2, pair), projection("FieldIndexOutOfRange"))),
      of(Shape.Number).map(n => Fault(Expr.Projection(name("Nat"), 0, n), projection("NotAStructure"))),
      of(Shape.Function).map(function =>
        Fault(Expr.Projection(name("Prod"), 0, function), projection("NotAStructure"))
      ),
      of(Shape.Pair).map(pair => Fault(Expr.Projection(name("Bool"), 0, pair), projection("StructureMismatch"))),
      Gen.const(Fault(Expr.Projection(name("Box"), 0, const("box")), projection("DataFromProposition")))
    )
  }

  /** Terms with one fault, reached under binders, in a `let` or as an argument, with the fault's kind. */
  val illTyped: Gen[Fault] = for {
    fault <- faults
    context <- Gen.oneOf(0, 1, 2, 3)
    number <- term(Shape.Number, 1, Vector.empty)
  } yield {
    val placed = context match {
      case 0 => fault.term
      case 1 => Expr.App(Expr.Lambda(name("v"), nat, fault.term, BinderInfo.Default), number)
      case 2 => Expr.Let(name("v"), nat, number, fault.term)
      case _ => Expr.applications(const("Prod.mk", Level.Zero, Level.Zero), List(nat, nat, number, fault.term))
    }
    fault.copy(term = placed)
  }
}

/** A well-typed term and its type. */
final case class TypedTerm(term: Expr, tpe: Expr)

/** Two well-typed terms to compare, and whether they are convertible, where a rule decides it. */
final case class TermPair(left: Expr, right: Expr, convertible: Option[Boolean])

/**
 * A term with one fault, and the kind of error it is rejected with: the case of the error, and for
 * an invalid projection its reason.
 */
final case class Fault(term: Expr, kind: String)
