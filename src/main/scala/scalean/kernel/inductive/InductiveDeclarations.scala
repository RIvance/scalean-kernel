package scalean.kernel.inductive

import scalean.kernel.contract.{InductiveError, KernelConfig, KernelError, KernelScope}
import scalean.kernel.environment.{ConstantInfo, ConstructorType, Declaration, Environment}
import scalean.kernel.term.{Expr, KnownNames, Level, LocalSupply, Name, Search}

/**
 * Admission of inductive declarations (the reference's `environment::add_inductive`): syntactic
 * checks, elimination of nested occurrences into an auxiliary mutual block, the checks and
 * constants of that block, and the restoration of the nested occurrences in its constants.
 */
object InductiveDeclarations {

  /** The constants the declaration adds: its types, then their constructors, then the recursors. */
  def admit(
    environment: Environment,
    declaration: Declaration.InductiveDeclaration,
    config: KernelConfig,
    locals: LocalSupply
  )(using scope: KernelScope): Vector[ConstantInfo] = {
    checkSyntax(declaration)
    val block = NestedElimination(environment, declaration, locals).eliminate()
    val constants = MutualBlock(
      environment,
      config,
      locals,
      declaration.levelParams,
      declaration.parameterCount,
      block.types,
      declaration.isUnsafe,
      block.auxiliaries.size
    ).admit()
    if block.auxiliaries.isEmpty then constants.all
    else NestedRestoration(environment, config, locals, declaration, block).restore(constants)
  }

  /** The environment extended by constants whose names it does not declare (`check_name`, then `add_core`). */
  private[inductive] def declare(environment: Environment, constants: Iterable[ConstantInfo])(using
    scope: KernelScope
  ): Environment = {
    constants.foldLeft(environment) { (extended, constant) =>
      if extended.contains(constant.name) then scope.fail(KernelError.AlreadyDeclared(constant.name))
      extended.add(constant)
    }
  }

  private def invalid(error: InductiveError)(using scope: KernelScope): Nothing = {
    scope.fail(KernelError.InvalidInductive(error))
  }

  /**
   * The block is not empty and its universe parameters are distinct; types and constructor types
   * are closed, mention no auxiliary constant, and use the block's types uniformly.
   */
  private def checkSyntax(declaration: Declaration.InductiveDeclaration)(using scope: KernelScope): Unit = {
    val first = declaration.types.headOption.getOrElse(invalid(InductiveError.EmptyBlock))
    if declaration.parameterCount < 0 then invalid(InductiveError.ParameterCountMismatch(first.name))
    declaration.levelParams.diff(declaration.levelParams.distinct).headOption.foreach { duplicate =>
      scope.fail(KernelError.DuplicateLevelParameter(duplicate))
    }
    val constructors = declaration.types.flatMap(_.constructors)
    val terms = declaration.types.map(inductiveType => inductiveType.name -> inductiveType.tpe) ++
      constructors.map(constructor => constructor.name -> constructor.tpe)
    terms.foreach { (name, term) =>
      if term.hasFreeVariables then scope.fail(KernelError.FreeVariables(name))
      if mentionsAuxiliaryName(term) then invalid(InductiveError.ReservedNestedPrefix(name))
    }
    constructors.foreach { constructor =>
      nonUniformOccurrence(declaration, constructor).foreach { inductive =>
        invalid(InductiveError.NonUniformOccurrence(constructor.name, inductive))
      }
    }
  }

  /**
   * Whether a term names a constant or projects a structure under the prefix of auxiliary types
   * (`check_no_nested_aux`): such names exist only while a nested declaration is checked.
   */
  private def mentionsAuxiliaryName(term: Expr): Boolean = term.existsSubterm { (subterm, _) =>
    subterm match {
      case Expr.Const(name, _) => KnownNames.nestedPrefix.isPrefixOf(name)
      case Expr.Projection(structureName, _, _) => KnownNames.nestedPrefix.isPrefixOf(structureName)
      case _ => false
    }
  }

  /**
   * A block type occurring in the constructor type other than applied to the block's universe
   * parameters and to its parameters, which under `d` binders are the bound variables `#(d−1)`, …,
   * `#(d−n)` (`check_uniform_ind_occs`). Reduction cannot create occurrences of the block's types,
   * so checking the syntactic ones covers every occurrence that later phases inspect. An
   * occurrence applied to more arguments is searched further, so that its indices are checked too.
   */
  private def nonUniformOccurrence(
    declaration: Declaration.InductiveDeclaration,
    constructor: ConstructorType
  ): Option[Name] = {
    val parameterCount = declaration.parameterCount
    val levels = declaration.levelParams.map(Level.Param(_))
    val names = declaration.types.map(_.name).toSet

    def isParameter(argument: Expr, position: Int, depth: Int): Boolean = argument match {
      case Expr.BVar(index) => index == depth - 1 - position
      case _ => false
    }

    val violations = constructor.tpe.collect { (subterm, depth) =>
      subterm.headConstant.filter(head => names.contains(head.name)) match {
        case Some(head) => {
          val arguments = subterm.arguments
          if arguments.size > parameterCount then {
            Search.Descend
          } else {
            val uniform =
              arguments.size == parameterCount &&
              depth >= parameterCount &&
              head.levels == levels &&
              arguments.indices.forall(position => isParameter(arguments(position), position, depth))
            if uniform then Search.Skip else Search.Found(head.name)
          }
        }
        case None => Search.Descend
      }
    }
    violations.headOption
  }
}
