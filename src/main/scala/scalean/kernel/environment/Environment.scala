package scalean.kernel.environment

import scalean.kernel.term.{KnownNames, Name}

/** A constant of a history, with the position of the declaration that introduced it. */
final private[environment] case class Placement(constant: ConstantInfo, position: Int)

/**
 * An immutable environment: the constants of the declarations before some position of a history,
 * plus the constants added to it since. Adding returns a successor; failed admissions therefore
 * leave the caller's environment intact.
 */
final class Environment private[environment] (
  history: Map[Name, Placement],
  horizon: Int,
  added: Map[Name, ConstantInfo]
) {
  def find(name: Name): Option[ConstantInfo] = added.get(name).orElse(fromHistory(name))

  private def fromHistory(name: Name): Option[ConstantInfo] = {
    history.get(name).filter(_.position < horizon).map(_.constant)
  }

  def contains(name: Name): Boolean = find(name).isDefined

  /** Adds constants without checking them; the kernel establishes their validity first. */
  def addAll(constants: IterableOnce[ConstantInfo]): Environment = {
    val extended = constants.iterator.foldLeft(added)((map, constant) => map.updated(constant.name, constant))
    new Environment(history, horizon, extended)
  }

  def add(constant: ConstantInfo): Environment = addAll(List(constant))

  /** Whether the quotient package is declared: `Quot` is the quotient constant. */
  lazy val isQuotientDeclared: Boolean = find(KnownNames.quot).exists {
    case _: ConstantInfo.Quotient => true
    case _ => false
  }

  def inductive(name: Name): Option[ConstantInfo.Inductive] = find(name).collect {
    case inductive: ConstantInfo.Inductive => inductive
  }

  def constructor(name: Name): Option[ConstantInfo.Constructor] = find(name).collect {
    case constructor: ConstantInfo.Constructor => constructor
  }

  def recursor(name: Name): Option[ConstantInfo.Recursor] = find(name).collect {
    case recursor: ConstantInfo.Recursor => recursor
  }

  /** An inductive type with exactly one constructor, no indices, and not recursive. */
  def isStructureLike(name: Name): Boolean = inductive(name).exists { inductive =>
    inductive.constructors.length == 1 && inductive.indexCount == 0 && !inductive.isRecursive
  }
}

object Environment {
  val empty: Environment = new Environment(Map.empty, 0, Map.empty)
}

/**
 * The environments of a sequence of declarations, sharing their constants: `before(position)` is
 * the environment the declaration at `position` is admitted to. One map holds every constant with
 * its position, so the environment before any declaration costs no copy.
 *
 * A constant whose name the history already holds does not replace the earlier one: declaring a
 * name again is an error of the later declaration, which its own admission reports, and the
 * declarations in between still see the earlier constant.
 */
final class EnvironmentHistory private (placements: Map[Name, Placement], val length: Int) {

  /** The history extended by one declaration, which introduces `constants`. */
  def append(constants: Iterable[ConstantInfo]): EnvironmentHistory = {
    val extended = constants.foldLeft(placements) { (map, constant) =>
      if map.contains(constant.name) then map else map.updated(constant.name, Placement(constant, length))
    }
    new EnvironmentHistory(extended, length + 1)
  }

  /** The environment of the declarations before `position`. */
  def before(position: Int): Environment = new Environment(placements, position, Map.empty)

  /** The position of the declaration that introduced the constant named `name`. */
  def positionOf(name: Name): Option[Int] = placements.get(name).map(_.position)

  /** The number of constants the declarations introduce. */
  def constantCount: Int = placements.size
}

object EnvironmentHistory {
  val empty: EnvironmentHistory = new EnvironmentHistory(Map.empty, 0)
}
