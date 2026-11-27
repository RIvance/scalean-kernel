package scalean.kernel.term

/**
 * A complete decision procedure for `∀σ. ⟦l₁⟧σ ≥ ⟦l₂⟧σ` (see `Level` for ⟦·⟧).
 *
 *  1. `imax a b` becomes `max a b` when `b` is never zero and `zero` when `b` is always zero.
 *  2. If an `imax a b` remains, some parameter `p` occurs in `b` outside every `succ`. Both cases
 *     are decided: `p := zero` and `p := succ p` (the new `p` stands for σ(p) − 1). Since
 *     ∀σ.φ ⇔ ∀σ.φ[p := 0] ∧ ∀σ.φ[p := p + 1], each split preserves the answer. Once no parameter
 *     of `b` occurs outside a `succ`, `b` is zero at the zero valuation only if it is always zero,
 *     so step 1 resolves the `imax`.
 *  3. Without `imax`, a level is the maximum of terms `p + k` and constants `k`. Then `l₁ ≥ l₂`
 *     iff every term of `l₂` is dominated by one term of `l₁`: `p + k` by some `p + k'` with
 *     `k' ≥ k` (take σ(p) large and every other parameter zero), a constant `k` by any term whose
 *     offset is at least `k`.
 *
 * Splitting is exponential only in the number of distinct parameters split, which the
 * declaration's universe parameters bound.
 */
object LevelOrder {
  def isGeq(greater: Level, smaller: Level): Boolean = {
    greater == smaller || smaller == Level.Zero || decide(greater, smaller)
  }

  def isEquivalent(left: Level, right: Level): Boolean = {
    left == right || (decide(left, right) && decide(right, left))
  }

  /** A term of an `imax`-free level: a parameter (or none, for a constant) plus an offset. */
  final private case class Term(parameter: Option[Name], offset: Int) {
    def dominates(other: Term): Boolean = other.parameter match {
      case None => offset >= other.offset
      case Some(_) => parameter == other.parameter && offset >= other.offset
    }
  }

  private def decide(greater: Level, smaller: Level): Boolean = {
    val (left, right) = (resolve(greater), resolve(smaller))
    splitCandidate(left).orElse(splitCandidate(right)) match {
      case Some(parameter) => {
        List(Level.Zero, Level.Succ(Level.Param(parameter))).forall { replacement =>
          decide(substitute(left, parameter, replacement), substitute(right, parameter, replacement))
        }
      }
      case None => terms(right).forall(term => terms(left).exists(_.dominates(term)))
    }
  }

  /** Step 1, everywhere in the level. */
  private def resolve(level: Level): Level = level match {
    case Level.Succ(predecessor) => Level.Succ(resolve(predecessor))
    case Level.Max(left, right) => Level.Max(resolve(left), resolve(right))
    case Level.IMax(left, right) => {
      val resolvedRight = resolve(right)
      if resolvedRight.isAlwaysZero then Level.Zero
      else if resolvedRight.isNeverZero then Level.Max(resolve(left), resolvedRight)
      else Level.IMax(resolve(left), resolvedRight)
    }
    case Level.Zero | Level.Param(_) => level
  }

  /** A parameter outside every `succ` in the right operand of a remaining `imax`. */
  private def splitCandidate(level: Level): Option[Name] = level match {
    case Level.IMax(left, right) => unguardedParameter(right).orElse(splitCandidate(left)).orElse(splitCandidate(right))
    case Level.Succ(predecessor) => splitCandidate(predecessor)
    case Level.Max(left, right) => splitCandidate(left).orElse(splitCandidate(right))
    case Level.Zero | Level.Param(_) => None
  }

  private def unguardedParameter(level: Level): Option[Name] = level match {
    case Level.Param(name) => Some(name)
    case Level.Max(left, right) => unguardedParameter(left).orElse(unguardedParameter(right))
    case Level.IMax(left, right) => unguardedParameter(left).orElse(unguardedParameter(right))
    case Level.Zero | Level.Succ(_) => None
  }

  private def substitute(level: Level, parameter: Name, replacement: Level): Level = level match {
    case Level.Param(name) => if name == parameter then replacement else level
    case Level.Succ(predecessor) => Level.Succ(substitute(predecessor, parameter, replacement))
    case Level.Max(left, right) => {
      Level.Max(substitute(left, parameter, replacement), substitute(right, parameter, replacement))
    }
    case Level.IMax(left, right) => {
      Level.IMax(substitute(left, parameter, replacement), substitute(right, parameter, replacement))
    }
    case Level.Zero => level
  }

  /** The terms of an `imax`-free level. */
  private def terms(level: Level): List[Term] = level match {
    case Level.Zero => List(Term(None, 0))
    case Level.Param(name) => List(Term(Some(name), 0))
    case Level.Succ(predecessor) => terms(predecessor).map(term => term.copy(offset = term.offset + 1))
    case Level.Max(left, right) => terms(left) ++ terms(right)
    case Level.IMax(_, _) => throw new IllegalStateException(s"unresolved imax in $level")
  }
}
