package scalean.kernel.environment

import scalean.kernel.term.{Expr, Level, LevelSubstitution, Name}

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
final case class ConstantVal(name: Name, levelParams: List[Name], tpe: Expr)

/** How a recursor reduces on one constructor: `rhs` applied to parameters, motives, minors and fields. */
final case class RecursorRule(constructor: Name, fieldCount: Int, rhs: Expr)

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

  def constantVal: ConstantVal = this match {
    case Axiom(value, _) => value
    case Definition(value, _, _, _, _) => value
    case Theorem(value, _, _) => value
    case Opaque(value, _, _, _) => value
    case Quotient(value, _) => value
    case Inductive(value, _, _, _, _, _, _, _, _) => value
    case Constructor(value, _, _, _, _, _) => value
    case Recursor(value, _, _, _, _, _, _, _, _) => value
  }

  def name: Name = constantVal.name
  def levelParams: List[Name] = constantVal.levelParams
  def tpe: Expr = constantVal.tpe

  /** Whether only unsafe declarations may use the constant. */
  def requiresUnsafeMode: Boolean = this match {
    case Axiom(_, unsafe) => unsafe
    case Definition(_, _, _, safety, _) => safety == DefinitionSafety.Unsafe
    case Theorem(_, _, _) | Quotient(_, _) => false
    case Opaque(_, _, unsafe, _) => unsafe
    case Inductive(_, _, _, _, _, _, _, unsafe, _) => unsafe
    case Constructor(_, _, _, _, _, unsafe) => unsafe
    case Recursor(_, _, _, _, _, _, _, _, unsafe) => unsafe
  }

  def kindName: String = this match {
    case Axiom(_, _) => "axiom"
    case Definition(_, _, _, _, _) => "definition"
    case Theorem(_, _, _) => "theorem"
    case Opaque(_, _, _, _) => "opaque constant"
    case Quotient(_, _) => "quotient constant"
    case Inductive(_, _, _, _, _, _, _, _, _) => "inductive type"
    case Constructor(_, _, _, _, _, _) => "constructor"
    case Recursor(_, _, _, _, _, _, _, _, _) => "recursor"
  }

  /** The type with the universe parameters replaced by `levels`; the caller checks the arity. */
  def instantiateType(levels: List[Level]): Expr = {
    if levels.isEmpty then tpe else tpe.instantiateLevelParams(LevelSubstitution.of(levelParams, levels))
  }
}

object ConstantInfo {
  extension (recursor: ConstantInfo.Recursor) {

    /** Position of the major premise among the recursor's arguments. */
    def majorIndex: Int = recursor.parameterCount + recursor.motiveCount + recursor.minorCount + recursor.indexCount

    /** The inductive type of the major premise, read off the recursor's type. */
    def majorInductive: Option[Name] = {
      def domainAt(term: Expr, position: Int): Option[Expr] = (term, position) match {
        case (Expr.Pi(_, domain, _, _), 0) => Some(domain)
        case (Expr.Pi(_, _, body, _), _) => domainAt(body, position - 1)
        case _ => None
      }
      domainAt(recursor.tpe, majorIndex).flatMap(_.headConstant).map(_.name)
    }

    def ruleFor(constructor: Name): Option[RecursorRule] = recursor.rules.find(_.constructor == constructor)
  }
}
