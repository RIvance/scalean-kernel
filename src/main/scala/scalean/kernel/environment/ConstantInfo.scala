package scalean.kernel.environment

import scala.annotation.tailrec

import scalean.kernel.term.{Expr, Level, LevelSubstitution, Name, Program}

/** Which of two definitions conversion unfolds first. */
enum UnfoldingOrder {
  case First, Second, Both
}

/** Reducibility hints of a definition: how eagerly conversion unfolds it. */
enum ReducibilityHints {
  case Opaque
  case Abbrev
  case Regular(height: Int)
}

object ReducibilityHints {

  /**
   * The reference's `compare` of hints: abbreviations are unfolded before other definitions,
   * definitions with opaque hints after all others, and among regular definitions the greater
   * height first; equal hints unfold both.
   */
  def unfoldingOrder(first: ReducibilityHints, second: ReducibilityHints): UnfoldingOrder = (first, second) match {
    case (Regular(firstHeight), Regular(secondHeight)) => {
      if firstHeight == secondHeight then UnfoldingOrder.Both
      else if firstHeight > secondHeight then UnfoldingOrder.First
      else UnfoldingOrder.Second
    }
    case (Opaque, Opaque) | (Abbrev, Abbrev) => UnfoldingOrder.Both
    case (Opaque, _) => UnfoldingOrder.Second
    case (_, Opaque) => UnfoldingOrder.First
    case (Abbrev, _) => UnfoldingOrder.First
    case (_, Abbrev) => UnfoldingOrder.Second
  }
}

enum DefinitionSafety {
  case Unsafe, Safe, Partial
}

object DefinitionSafety {

  /** The mode in which a declaration that is unsafe or not is checked. */
  def of(isUnsafe: Boolean): DefinitionSafety = if isUnsafe then Unsafe else Safe
}

enum QuotientKind {
  case Type, Constructor, Lift, Induction
}

/** Name, universe parameters and type: what every constant has. */
final case class ConstantVal(name: Name, levelParams: List[Name], tpe: Expr) {

  /** The type, compiled once, when it is first checked or instantiated. */
  lazy val typeProgram: Program = Program.of(tpe)
}

/** How a recursor reduces on one constructor: `rhs` applied to parameters, motives, minors and fields. */
final case class RecursorRule(constructor: Name, fieldCount: Int, rhs: Expr) {

  /** The right-hand side, compiled once, when the rule first reduces. */
  lazy val program: Program = Program.of(rhs)

  /** The fields of an application of the rule's constructor: its last `fieldCount` arguments, if it has them. */
  def fieldsOf[A](arguments: Vector[A]): Option[Vector[A]] = {
    Option.when(fieldCount <= arguments.size)(arguments.takeRight(fieldCount))
  }
}

/**
 * What δ-reduction unfolds a constant to: its value over the constant's universe parameters, and
 * the hints that order the unfolding in conversion.
 */
final case class Unfolding(levelParams: List[Name], value: Expr, hints: ReducibilityHints) {

  /** The value, compiled once, when it is first checked or unfolded. */
  lazy val program: Program = Program.of(value)

  /** The value with the universe parameters replaced by `levels`, one for each parameter. */
  def instantiate(levels: List[Level]): Expr = value.instantiateLevelParams(LevelSubstitution.of(levelParams, levels))
}

/**
 * The constants of an environment, mirroring Lean's `ConstantInfo`. Equality compares every field;
 * terms compare by alpha-equivalence.
 */
enum ConstantInfo {
  case Axiom(value: ConstantVal, isUnsafe: Boolean)

  case Definition(
    value: ConstantVal,
    body: Expr,
    hints: ReducibilityHints,
    safety: DefinitionSafety,
    all: List[Name]
  )

  case Theorem(value: ConstantVal, body: Expr, all: List[Name])

  case Opaque(value: ConstantVal, body: Expr, isUnsafe: Boolean, all: List[Name])

  case Quotient(value: ConstantVal, kind: QuotientKind)

  case Inductive(
    value: ConstantVal,
    parameterCount: Int,
    indexCount: Int,
    all: List[Name],
    constructors: List[Name],
    nestedCount: Int,
    isRecursive: Boolean,
    isUnsafe: Boolean,
    isReflexive: Boolean
  )

  case Constructor(
    value: ConstantVal,
    inductive: Name,
    index: Int,
    parameterCount: Int,
    fieldCount: Int,
    isUnsafe: Boolean
  )

  case Recursor(
    value: ConstantVal,
    all: List[Name],
    parameterCount: Int,
    indexCount: Int,
    motiveCount: Int,
    minorCount: Int,
    rules: List[RecursorRule],
    isK: Boolean,
    isUnsafe: Boolean
  )

  /** The name, universe parameters and type, which every case carries as its first field. */
  def value: ConstantVal

  def name: Name = value.name
  def levelParams: List[Name] = value.levelParams
  def tpe: Expr = value.tpe

  /** Whether only unsafe declarations may use the constant. */
  def requiresUnsafeMode: Boolean = this match {
    case axiom: Axiom => axiom.isUnsafe
    case definition: Definition => definition.safety == DefinitionSafety.Unsafe
    case _: Theorem | _: Quotient => false
    case opaque: Opaque => opaque.isUnsafe
    case inductive: Inductive => inductive.isUnsafe
    case constructor: Constructor => constructor.isUnsafe
    case recursor: Recursor => recursor.isUnsafe
  }

  /** The type with the universe parameters replaced by `levels`, one for each parameter. */
  def instantiateType(levels: List[Level]): Expr = tpe.instantiateLevelParams(LevelSubstitution.of(levelParams, levels))

  /**
   * How δ-reduction unfolds the constant. A definition unfolds at its own hints; a theorem has a
   * value too and unfolds at the opaque hint, so that conversion unfolds it after every definition.
   * Opaque constants and axioms never unfold; the constants of inductive types and of the quotient
   * reduce by their own rules.
   */
  lazy val unfolding: Option[Unfolding] = this match {
    case definition: Definition => Some(Unfolding(levelParams, definition.body, definition.hints))
    case theorem: Theorem => Some(Unfolding(levelParams, theorem.body, ReducibilityHints.Opaque))
    case _: Axiom | _: Opaque | _: Quotient | _: Inductive | _: Constructor | _: Recursor => None
  }
}

object ConstantInfo {
  extension (recursor: ConstantInfo.Recursor) {

    /** Position of the major premise among the recursor's arguments. */
    def majorIndex: Int = recursor.parameterCount + recursor.motiveCount + recursor.minorCount + recursor.indexCount

    /** The inductive type of the major premise, read off the recursor's type. */
    def majorInductive: Option[Name] = domainAt(recursor.tpe, majorIndex).flatMap(_.headConstant).map(_.name)

    /**
     * Whether the recursor eliminates into every sort rather than only into `Prop`: its motives,
     * the binders after the parameters, end in a sort that is not always zero.
     */
    def isLargeEliminating: Boolean = {
      domainAt(recursor.tpe, recursor.parameterCount).flatMap(codomainSort).exists(!_.isAlwaysZero)
    }

    def ruleFor(constructor: Name): Option[RecursorRule] = recursor.rules.find(_.constructor == constructor)
  }

  /** The domain of the Π binder at `position`. */
  @tailrec
  private def domainAt(term: Expr, position: Int): Option[Expr] = (term, position) match {
    case (Expr.Pi(_, domain, _, _), 0) => Some(domain)
    case (Expr.Pi(_, _, body, _), _) => domainAt(body, position - 1)
    case _ => None
  }

  /** The level of the sort a Π telescope ends in. */
  @tailrec
  private def codomainSort(term: Expr): Option[Level] = term match {
    case Expr.Pi(_, _, body, _) => codomainSort(body)
    case Expr.Sort(level) => Some(level)
    case _ => None
  }
}
