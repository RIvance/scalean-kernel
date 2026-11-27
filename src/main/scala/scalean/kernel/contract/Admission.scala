package scalean.kernel.contract

import scalean.kernel.environment.{ConstantInfo, Environment}

/** The environment extended by a declaration, and the constants the declaration added, in order. */
final case class Admission(environment: Environment, constants: Vector[ConstantInfo])
