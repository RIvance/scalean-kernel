package scalean.kernel.semantic

import scalean.kernel.environment.ConstantInfo
import scalean.kernel.term.{Level, LevelSubstitution, Name}

/**
 * A constant at universe levels, as one session sees it: its type, the value δ-reduction unfolds it
 * to, and the right-hand sides of its recursor rules, each made from the constant's programs at
 * those levels and evaluated once, when first needed. A session makes one instance per constant and
 * levels (`Evaluator.instance`), so that a constant's value is evaluated once however often it is
 * unfolded.
 */
final class Instance private[semantic] (constant: ConstantInfo, levels: List[Level])(using session: Evaluator) {
  private val substitution = LevelSubstitution.of(constant.levelParams, levels)

  lazy val tpe: Value = session.activate(constant.value.typeProgram, substitution).force

  /** The value δ-reduction unfolds the constant to, if it unfolds. */
  lazy val value: Option[Value] = {
    constant.unfolding.map(unfolding => session.activate(unfolding.program, substitution).force)
  }

  /** The right-hand sides of a recursor's rules, by constructor, each evaluated when first forced. */
  private lazy val rules: Map[Name, Thunk] = constant match {
    case recursor: ConstantInfo.Recursor => {
      recursor.rules.map(rule => rule.constructor -> session.activate(rule.program, substitution)).toMap
    }
    case _ => Map.empty
  }

  /** The right-hand side of the recursor rule for `constructor`. */
  def rule(constructor: Name): Option[Value] = rules.get(constructor).map(_.force)
}
