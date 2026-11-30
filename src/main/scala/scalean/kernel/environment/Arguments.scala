package scalean.kernel.environment

/**
 * The arguments of an application of a recursor, by the parts of its telescope: the parameters,
 * motives and minor premises, the indices, the major premise, and any arguments after it.
 */
final case class RecursorArguments[A](recursor: ConstantInfo.Recursor, arguments: Vector[A]) {

  /** Whether the arguments end with the major premise, the application that ι-reduction looks at. */
  def isSaturated: Boolean = arguments.size == recursor.majorIndex + 1

  /** The major premise, in an application that reaches it. */
  def major: A = arguments(recursor.majorIndex)

  /** The parameters, motives and minor premises, which a rule's right-hand side takes before the fields. */
  def beforeIndices: Vector[A] = arguments.take(recursor.parameterCount + recursor.motiveCount + recursor.minorCount)
}

/** The arguments of an application of a constructor: the parameters of its type, then its fields. */
final case class ConstructorArguments[A](constructor: ConstantInfo.Constructor, arguments: Vector[A]) {

  /** Whether the constructor is applied to exactly its parameters and fields. */
  def isComplete: Boolean = arguments.size == constructor.parameterCount + constructor.fieldCount

  def parameters: Vector[A] = arguments.take(constructor.parameterCount)

  def fields: Vector[A] = arguments.drop(constructor.parameterCount)

  /** The field at `index`, counted from 0, if the application has it. */
  def field(index: Int): Option[A] = arguments.lift(constructor.parameterCount + index)
}

/** The arguments of an application of an inductive type: its parameters, then its indices. */
final case class InductiveArguments[A](inductive: ConstantInfo.Inductive, arguments: Vector[A]) {

  /** Whether the type is applied to exactly its parameters and indices. */
  def isComplete: Boolean = arguments.size == inductive.parameterCount + inductive.indexCount

  def parameters: Vector[A] = arguments.take(inductive.parameterCount)
}
