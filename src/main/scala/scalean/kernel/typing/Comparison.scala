package scalean.kernel.typing

/** A comparison step that decided the question, or not. */
private[typing] enum Outcome {
  case Equal, Different, Undecided

  /** This outcome if it decides the question, otherwise `other`. */
  def orElse(other: => Outcome): Outcome = if this == Undecided then other else this
}

private[typing] object Outcome {
  def of(equal: Boolean): Outcome = if equal then Equal else Different
}

/** The result of lazy delta reduction on two sides: an answer, or two sides neither of which unfolds further. */
private[typing] enum Delta[+A] {
  case Decided(equal: Boolean)
  case Stuck(left: A, right: A)
}

/** One step of lazy delta reduction on two sides, followed by the quick check. */
private[typing] enum DeltaStep[+A] {

  /** Neither side unfolds. */
  case Stuck

  /**
   * The sides are equal: two applications of one definition with a regular hint and equal
   * arguments, or the sides after unfolding.
   */
  case Equal

  /** After unfolding, the quick check found the sides different. */
  case Different(left: A, right: A)

  /** Unfolded sides, each in weak head normal form with cheap projections, that the quick check does not decide. */
  case Continue(left: A, right: A)
}
