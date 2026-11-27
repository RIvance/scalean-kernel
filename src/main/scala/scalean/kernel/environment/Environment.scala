package scalean.kernel.environment

import scalean.kernel.term.Name

/**
 * An immutable environment: the admitted constants and whether the quotient package is declared.
 * Adding returns a successor; failed admissions therefore leave the caller's environment intact.
 */
final class Environment private (constants: Map[Name, ConstantInfo], val isQuotientDeclared: Boolean) {
  def find(name: Name): Option[ConstantInfo] = constants.get(name)

  def contains(name: Name): Boolean = constants.contains(name)

  def size: Int = constants.size

  /** Adds constants without checking them; the kernel establishes their validity first. */
  def addAll(added: IterableOnce[ConstantInfo]): Environment = {
    new Environment(
      added.iterator.foldLeft(constants)((map, constant) => map.updated(constant.name, constant)),
      isQuotientDeclared
    )
  }

  def add(constant: ConstantInfo): Environment =
    new Environment(constants.updated(constant.name, constant), isQuotientDeclared)

  def withQuotientDeclared: Environment = new Environment(constants, isQuotientDeclared = true)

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
  val empty: Environment = new Environment(Map.empty, isQuotientDeclared = false)
}
