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
