package scalean.kernel.environment

import scalean.kernel.term.{Expr, KnownNames, Name}

/** The declarations the kernel admits, mirroring Lean's `Declaration`. */
enum Declaration {
  case AxiomDeclaration(constant: ConstantInfo.Axiom)
  case DefinitionDeclaration(constant: ConstantInfo.Definition)
  case TheoremDeclaration(constant: ConstantInfo.Theorem)
  case OpaqueDeclaration(constant: ConstantInfo.Opaque)
  case MutualDefinitionDeclaration(constants: List[ConstantInfo.Definition])
  case QuotientDeclaration
  case InductiveDeclaration(levelParams: List[Name], parameterCount: Int, types: List[InductiveType], isUnsafe: Boolean)

  /** The constants the declaration states outright; an inductive or quotient declaration's constants are derived. */
  def statedConstants: List[ConstantInfo] = this match {
    case AxiomDeclaration(constant) => List(constant)
    case DefinitionDeclaration(constant) => List(constant)
    case TheoremDeclaration(constant) => List(constant)
    case OpaqueDeclaration(constant) => List(constant)
    case MutualDefinitionDeclaration(constants) => constants
    case QuotientDeclaration | InductiveDeclaration(_, _, _, _) => Nil
  }

  /** The terms the declaration states: the types and values of its constants, and its constructor types. */
  def terms: List[Expr] = this match {
    case AxiomDeclaration(constant) => List(constant.tpe)
    case DefinitionDeclaration(constant) => List(constant.tpe, constant.body)
    case TheoremDeclaration(constant) => List(constant.tpe, constant.body)
    case OpaqueDeclaration(constant) => List(constant.tpe, constant.body)
    case MutualDefinitionDeclaration(constants) => constants.flatMap(constant => List(constant.tpe, constant.body))
    case QuotientDeclaration => Nil
    case InductiveDeclaration(_, _, types, _) => types.flatMap(tpe => tpe.tpe :: tpe.constructors.map(_.tpe))
  }

  /** A name identifying the declaration in diagnostics. */
  def displayName: Name = this match {
    case AxiomDeclaration(constant) => constant.name
    case DefinitionDeclaration(constant) => constant.name
    case TheoremDeclaration(constant) => constant.name
    case OpaqueDeclaration(constant) => constant.name
    case MutualDefinitionDeclaration(constants) => constants.headOption.map(_.name).getOrElse(Name.Anonymous)
    case QuotientDeclaration => KnownNames.quot
    case InductiveDeclaration(_, _, types, _) => types.headOption.map(_.name).getOrElse(Name.Anonymous)
  }
}

final case class InductiveType(name: Name, tpe: Expr, constructors: List[ConstructorType])

final case class ConstructorType(name: Name, tpe: Expr)
