package scalean.replay

import scalean.kernel.Kernel
import scalean.kernel.contract.Admission
import scalean.kernel.contract.KernelConfig
import scalean.kernel.environment.{
  ConstantInfo,
  ConstantVal,
  ConstructorType,
  Declaration,
  DefinitionSafety,
  Environment,
  InductiveType
}
import scalean.kernel.quotient.Quotient
import scalean.kernel.term.Name
import scalean.source.{DeclarationSource, SourceDeclaration, SourceError}
import scalean.util.Result

/** What a successful replay established. */
final case class ReplaySummary(header: SourceDeclaration.Header, declarations: Long, constants: Int)

/**
 * Replays a source: admits its declarations in order and verifies every constant the kernel
 * derives against the exported one. Exported data that the kernel can derive is never trusted.
 */
final class Replay(config: KernelConfig) {

  def run(source: DeclarationSource): Result[ReplaySummary, ReplayError | SourceError] = {
    source.fold(ReplayState.initial)(step).flatMap(finish)
  }

  /** The replay so far: the environment, the header, and unsafe or partial definitions awaiting their block. */
  final private case class ReplayState(
    environment: Environment,
    header: Option[SourceDeclaration.Header],
    pending: Vector[ConstantInfo.Definition],
    declarations: Long
  )

  private object ReplayState {
    val initial: ReplayState = ReplayState(Environment.empty, None, Vector.empty, 0)
  }

  private def invalid[T](problem: StreamProblem): Result[T, ReplayError] =
    Result.Err(ReplayError.InvalidStream(problem))

  private def step(state: ReplayState, declaration: SourceDeclaration): Result[ReplayState, ReplayError] = {
    (declaration, state.header) match {
      case (header: SourceDeclaration.Header, None) => Result.Ok(state.copy(header = Some(header)))
      case (_: SourceDeclaration.Header, Some(_)) => invalid(StreamProblem.RepeatedHeader)
      case (_, None) => invalid(StreamProblem.MissingHeader)
      case (SourceDeclaration.Constant(constant), Some(_)) => replayConstant(state, constant)
      case (block: SourceDeclaration.InductiveBlock, Some(_)) => replayBlock(state, block)
    }
  }

  private def finish(state: ReplayState): Result[ReplaySummary, ReplayError] = {
    (state.header, state.pending.headOption) match {
      case (None, _) => invalid(StreamProblem.MissingHeader)
      case (_, Some(first)) => invalid(StreamProblem.IncompleteMutualBlock(missingFrom(first.all, state.pending)))
      case (Some(header), None) => Result.Ok(ReplaySummary(header, state.declarations, state.environment.size))
    }
  }

  private def admit(state: ReplayState, declaration: Declaration): Result[(ReplayState, Admission), ReplayError] = {
    Kernel.add(state.environment, declaration, config) match {
      case Result.Ok(admission) => {
        Result.Ok((state.copy(environment = admission.environment, declarations = state.declarations + 1), admission))
      }
      case Result.Err(error) => Result.Err(ReplayError.Rejected(declaration.displayName, error))
    }
  }

  private def replayConstant(state: ReplayState, constant: ConstantInfo): Result[ReplayState, ReplayError] = {
    def admitted(declaration: Declaration): Result[ReplayState, ReplayError] = admit(state, declaration).map(_._1)
    constant match {
      case axiom: ConstantInfo.Axiom => admitted(Declaration.AxiomDeclaration(axiom))
      case definition: ConstantInfo.Definition if definition.safety == DefinitionSafety.Safe => {
        admitted(Declaration.DefinitionDeclaration(definition))
      }
      case definition: ConstantInfo.Definition => buffer(state, definition)
      case theorem: ConstantInfo.Theorem => admitted(Declaration.TheoremDeclaration(theorem))
      case opaque: ConstantInfo.Opaque => admitted(Declaration.OpaqueDeclaration(opaque))
      case quotient: ConstantInfo.Quotient => replayQuotient(state, quotient)
      case derived => invalid(StreamProblem.OutsideBlock(derived.name))
    }
  }

  private def missingFrom(block: List[Name], pending: Vector[ConstantInfo.Definition]): List[Name] = {
    block.filterNot(pending.map(_.name).contains)
  }

  /**
   * Unsafe and partial definitions may refer to each other, so they are admitted as one mutual
   * declaration once every definition their `all` lists has been read.
   */
  private def buffer(state: ReplayState, definition: ConstantInfo.Definition): Result[ReplayState, ReplayError] = {
    val block = state.pending.headOption.fold(definition.all)(_.all)
    if !definition.all.contains(definition.name) then {
      invalid(StreamProblem.NotInOwnBlock(definition.name))
    } else if definition.all != block then {
      invalid(StreamProblem.IncompleteMutualBlock(missingFrom(block, state.pending)))
    } else {
      val pending = state.pending :+ definition
      if missingFrom(block, pending).nonEmpty then {
        Result.Ok(state.copy(pending = pending))
      } else {
        val ordered = block.flatMap(name => pending.find(_.name == name))
        admit(state.copy(pending = Vector.empty), Declaration.MutualDefinitionDeclaration(ordered)).map(_._1)
      }
    }
  }

  /** The first quotient constant declares the quotient package; each must be the kernel's own. */
  private def replayQuotient(state: ReplayState, quotient: ConstantInfo.Quotient): Result[ReplayState, ReplayError] = {
    val declared = {
      if state.environment.isQuotientDeclared then Result.Ok(state)
      else admit(state, Declaration.QuotientDeclaration).map(_._1)
    }
    declared.flatMap { next =>
      if Quotient.constants.contains(quotient) then Result.Ok(next)
      else Result.Err(ReplayError.NonCanonicalQuotient(quotient.name))
    }
  }

  /**
   * A mutual block becomes the declaration of its types with the constructors each lists; the
   * constants the kernel derives from it must be exactly the exported ones.
   */
  private def replayBlock(
    state: ReplayState,
    block: SourceDeclaration.InductiveBlock
  ): Result[ReplayState, ReplayError] = {
    val exported: Vector[ConstantInfo] = block.types ++ block.constructors ++ block.recursors
    for {
      first <- Result.fromOption(block.types.headOption, ReplayError.InvalidStream(StreamProblem.EmptyBlock))
      _ <- unique(exported)
      types <- Result.traverse(block.types)(inductiveType(_, block))
      _ <-
        block.constructors.find(constructor => !block.types.exists(_.constructors.contains(constructor.name))) match {
          case Some(unlisted) => invalid(StreamProblem.UnlistedConstructor(unlisted.name))
          case None => Result.Ok(())
        }
      declaration =
        Declaration.InductiveDeclaration(first.levelParams, first.parameterCount, types.toList, first.isUnsafe)
      admitted <- admit(state, declaration)
      (next, admission) = admitted
      _ <- verifyDerived(exported, admission.constants)
    } yield next
  }

  private def unique(constants: Vector[ConstantInfo]): Result[Unit, ReplayError] = {
    val names = constants.map(_.name)
    names.diff(names.distinct).headOption match {
      case Some(duplicate) => invalid(StreamProblem.DuplicateConstant(duplicate))
      case None => Result.Ok(())
    }
  }

  private def inductiveType(
    inductive: ConstantInfo.Inductive,
    block: SourceDeclaration.InductiveBlock
  ): Result[InductiveType, ReplayError] = {
    Result
      .traverse(inductive.constructors) { name =>
        block.constructors.find(_.name == name) match {
          case Some(constructor) => Result.Ok(ConstructorType(name, constructor.tpe))
          case None => invalid(StreamProblem.UnexportedConstructor(name))
        }
      }
      .map(constructors => InductiveType(inductive.name, inductive.tpe, constructors.toList))
  }

  /** Every derived constant is exported and equal to the exported one, and nothing else is exported. */
  private def verifyDerived(
    exported: Vector[ConstantInfo],
    derived: Vector[ConstantInfo]
  ): Result[Unit, ReplayError] = {
    val exportedByName = exported.map(constant => constant.name -> constant).toMap
    val derivedNames = derived.map(_.name).toSet
    val mismatch = derived.iterator.map { constant =>
      exportedByName.get(constant.name) match {
        case None => Some(ReplayError.NotExported(constant.name))
        case Some(exportedConstant) if exportedConstant != constant => {
          Some(ReplayError.DerivedMismatch(constant.name, differingFields(exportedConstant, constant)))
        }
        case Some(_) => None
      }
    }
    val unexpected = exported.iterator.collect {
      case constant if !derivedNames.contains(constant.name) => ReplayError.NotDerived(constant.name)
    }
    mismatch.flatten.concat(unexpected).nextOption() match {
      case Some(error) => Result.Err(error)
      case None => Result.Ok(())
    }
  }

  /** The fields in which two constants differ; a constant's name, parameters and type are listed separately. */
  private def differingFields(exported: ConstantInfo, derived: ConstantInfo): List[String] = {
    if exported.ordinal != derived.ordinal then {
      List("kind")
    } else {
      fieldsOf(exported).zip(fieldsOf(derived)).flatMap {
        case ((field, left: ConstantVal), (_, right: ConstantVal)) => {
          fieldsOf(left).zip(fieldsOf(right)).collect { case ((inner, a), (_, b)) if a != b => s"$field.$inner" }
        }
        case ((field, left), (_, right)) => if left == right then Nil else List(field)
      }
    }
  }

  private def fieldsOf(value: Product): List[(String, Any)] =
    value.productElementNames.zip(value.productIterator).toList
}
