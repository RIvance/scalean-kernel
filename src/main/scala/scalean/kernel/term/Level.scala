package scalean.kernel.term

/**
 * Universe levels. For a valuation σ of the parameters:
 *
 * {{{
 * ⟦zero⟧σ = 0    ⟦succ ℓ⟧σ = ⟦ℓ⟧σ + 1    ⟦max a b⟧σ = max(⟦a⟧σ, ⟦b⟧σ)    ⟦param p⟧σ = σ(p)
 * ⟦imax a b⟧σ = 0 if ⟦b⟧σ = 0, otherwise max(⟦a⟧σ, ⟦b⟧σ)
 * }}}
 *
 * Equality is structural; semantic comparison is `LevelOrder`.
 */
enum Level {
  case Zero
  case Succ(predecessor: Level)
  case Max(left: Level, right: Level)
  case IMax(left: Level, right: Level)
  case Param(name: Name)

  def succ: Level = Level.Succ(this)

  /** `(base, k)` such that this level is `succ^k base` and `base` is not a successor. */
  def toOffset: (Level, Int) = this match {
    case Level.Succ(predecessor) => {
      val (base, offset) = predecessor.toOffset
      (base, offset + 1)
    }
    case _ => (this, 0)
  }

  /** A numeral `succ^k zero`. */
  def isExplicit: Boolean = toOffset._1 == Level.Zero

  /**
   * ⟦ℓ⟧σ ≠ 0 for every σ. Level operations are monotone in σ, so this holds iff the level is
   * non-zero at the zero valuation, which these rules compute (the reference's `is_not_zero`).
   */
  def isNeverZero: Boolean = this match {
    case Level.Zero | Level.Param(_) => false
    case Level.Succ(_) => true
    case Level.Max(left, right) => left.isNeverZero || right.isNeverZero
    case Level.IMax(_, right) => right.isNeverZero
  }

  /** ⟦ℓ⟧σ = 0 for every σ, by the same monotonicity (the reference's `normalizes_to_zero`). */
  def isAlwaysZero: Boolean = this match {
    case Level.Zero => true
    case Level.Param(_) | Level.Succ(_) => false
    case Level.Max(left, right) => left.isAlwaysZero && right.isAlwaysZero
    case Level.IMax(_, right) => right.isAlwaysZero
  }

  /** The parameters occurring in the level, in order of first occurrence. */
  def parameters: List[Name] = occurrences.distinct

  private def occurrences: List[Name] = this match {
    case Level.Zero => Nil
    case Level.Param(name) => List(name)
    case Level.Succ(predecessor) => predecessor.occurrences
    case Level.Max(left, right) => left.occurrences ++ right.occurrences
    case Level.IMax(left, right) => left.occurrences ++ right.occurrences
  }

  def hasParameters: Boolean = this match {
    case Level.Zero => false
    case Level.Param(_) => true
    case Level.Succ(predecessor) => predecessor.hasParameters
    case Level.Max(left, right) => left.hasParameters || right.hasParameters
    case Level.IMax(left, right) => left.hasParameters || right.hasParameters
  }

  /**
   * Substitutes parameters, rebuilding changed nodes with the simplifying constructors and keeping
   * unchanged nodes as they are (the reference's `instantiate`). Generated recursors expose the
   * result, so it must simplify exactly as the reference does.
   */
  def instantiate(substitution: LevelSubstitution): Level = this match {
    case Level.Param(name) => substitution.lookup(name).getOrElse(this)
    case Level.Succ(predecessor) => {
      val updated = predecessor.instantiate(substitution)
      if updated eq predecessor then this else Level.Succ(updated)
    }
    case Level.Max(left, right) => {
      val (updatedLeft, updatedRight) = (left.instantiate(substitution), right.instantiate(substitution))
      if (updatedLeft eq left) && (updatedRight eq right) then this else Level.max(updatedLeft, updatedRight)
    }
    case Level.IMax(left, right) => {
      val (updatedLeft, updatedRight) = (left.instantiate(substitution), right.instantiate(substitution))
      if (updatedLeft eq left) && (updatedRight eq right) then this else Level.imax(updatedLeft, updatedRight)
    }
    case Level.Zero => this
  }

  override def toString: String = {
    val (base, offset) = toOffset
    val shown = base match {
      case Level.Zero => offset.toString
      case Level.Param(name) => name.toString
      case Level.Max(left, right) => s"max ($left) ($right)"
      case Level.IMax(left, right) => s"imax ($left) ($right)"
      case Level.Succ(_) => throw new IllegalStateException("an offset base is never a successor")
    }
    if offset == 0 || base == Level.Zero then shown else s"$shown+$offset"
  }
}

object Level {
  val one: Level = Succ(Zero)

  def ofNat(value: Int): Level = Iterator.iterate(Zero: Level)(Succ(_)).drop(value).next()

  /** The reference's simplifying `mk_max`. */
  def max(left: Level, right: Level): Level = {
    val (leftBase, leftOffset) = left.toOffset
    val (rightBase, rightOffset) = right.toOffset
    if left.isExplicit && right.isExplicit then {
      if leftOffset >= rightOffset then left else right
    } else if left == right then {
      left
    } else if left == Zero then {
      right
    } else if right == Zero then {
      left
    } else if isArgumentOfMax(left, right) then {
      right
    } else if isArgumentOfMax(right, left) then {
      left
    } else if leftBase == rightBase then {
      if leftOffset > rightOffset then left else right
    } else {
      Max(left, right)
    }
  }

  /** The reference's simplifying `mk_imax`. */
  def imax(left: Level, right: Level): Level = {
    if right.isNeverZero then max(left, right)
    else if right == Zero then right
    else if left == Zero || left == one then right
    else if left == right then left
    else IMax(left, right)
  }

  /** `candidate` is an argument of `level`, which is a `max`. */
  private def isArgumentOfMax(candidate: Level, level: Level): Boolean = level match {
    case Max(first, second) => first == candidate || second == candidate
    case _ => false
  }
}

/** A substitution of universe parameters by levels, as used to instantiate a constant. */
final case class LevelSubstitution(bindings: Map[Name, Level]) {
  def lookup(name: Name): Option[Level] = bindings.get(name)
  def isEmpty: Boolean = bindings.isEmpty
}

object LevelSubstitution {

  /** Pairs parameters and levels positionally; the caller establishes that the lengths agree. */
  def of(parameters: List[Name], levels: List[Level]): LevelSubstitution = {
    require(parameters.length == levels.length, "a level substitution needs one level per parameter")
    LevelSubstitution(parameters.zip(levels).toMap)
  }
}
