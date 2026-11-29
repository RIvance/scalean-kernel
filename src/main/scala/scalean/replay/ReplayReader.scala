package scalean.replay

import scalean.kernel.environment.{
  ConstantInfo,
  ConstructorType,
  Declaration,
  DefinitionSafety,
  EnvironmentHistory,
  InductiveType
}
import scalean.kernel.quotient.Quotient
import scalean.kernel.term.Name
import scalean.source.SourceDeclaration
import scalean.util.{Duplicates, Result}

/** The definitions of one mutual block read so far, by name, and the names the block lists. */
final private[replay] case class PendingBlock(all: List[Name], definitions: Map[Name, ConstantInfo.Definition]) {
  def missing: List[Name] = all.filterNot(definitions.contains)

  def including(definition: ConstantInfo.Definition): PendingBlock = {
    copy(definitions = definitions.updated(definition.name, definition))
  }
}

/**
 * Reads a source's declarations into replay nodes, in the order a sequential replay admits them,
 * and keeps the history of the environments they declare, built from the exported constants. It
 * checks only the structure of the declaration stream; everything else is a node's own check.
 *
 * @param history every constant read so far, at the position of its node
 * @param pending the mutual block of unsafe or partial definitions being read
 * @param quotientDeclared whether a node declares the quotient package
 */
final private[replay] case class ReplayReader(
  history: EnvironmentHistory,
  pending: Option[PendingBlock],
  quotientDeclared: Boolean
) {

  /** The reader after `declaration`, and the node it completes, if any. */
  def read(declaration: SourceDeclaration): (ReplayReader, Option[ReplayNode]) = declaration match {
    case SourceDeclaration.Constant(constant) => readConstant(constant)
    case block: SourceDeclaration.InductiveBlock => readBlock(block)
  }

  /** The node of a source that ends here: none, unless a mutual block is incomplete. */
  def finish: Option[ReplayNode] = pending.map { block =>
    emit(ReplayTask.Reject(ReplayError.InvalidStream(StreamProblem.IncompleteMutualBlock(block.missing))))._2
  }

  private def emit(task: ReplayTask): (ReplayReader, ReplayNode) = {
    val node = ReplayNode(history.length, task, task.mentions.flatMap(history.positionOf))
    (copy(history = history.append(task.constants)), node)
  }

  private def emitted(task: ReplayTask): (ReplayReader, Option[ReplayNode]) = {
    val (next, node) = emit(task)
    (next, Some(node))
  }

  private def rejected(problem: StreamProblem): (ReplayReader, Option[ReplayNode]) = {
    emitted(ReplayTask.Reject(ReplayError.InvalidStream(problem)))
  }

  private def readConstant(constant: ConstantInfo): (ReplayReader, Option[ReplayNode]) = constant match {
    case axiom: ConstantInfo.Axiom => emitted(ReplayTask.Admit(Declaration.AxiomDeclaration(axiom)))
    case definition: ConstantInfo.Definition if definition.safety == DefinitionSafety.Safe => {
      emitted(ReplayTask.Admit(Declaration.DefinitionDeclaration(definition)))
    }
    case definition: ConstantInfo.Definition => buffer(definition)
    case theorem: ConstantInfo.Theorem => emitted(ReplayTask.Admit(Declaration.TheoremDeclaration(theorem)))
    case opaque: ConstantInfo.Opaque => emitted(ReplayTask.Admit(Declaration.OpaqueDeclaration(opaque)))
    case quotient: ConstantInfo.Quotient => readQuotient(quotient)
    case derived => rejected(StreamProblem.OutsideBlock(derived.name))
  }

  /**
   * Unsafe and partial definitions may refer to each other, so they are admitted as one mutual
   * declaration, in the order their `all` lists them, once every one of them has been read.
   */
  private def buffer(definition: ConstantInfo.Definition): (ReplayReader, Option[ReplayNode]) = {
    val block = pending.getOrElse(PendingBlock(definition.all, Map.empty))
    if !definition.all.contains(definition.name) then {
      rejected(StreamProblem.NotInOwnBlock(definition.name))
    } else if definition.all != block.all then {
      rejected(StreamProblem.IncompleteMutualBlock(block.missing))
    } else if block.definitions.contains(definition.name) then {
      rejected(StreamProblem.DuplicateConstant(definition.name))
    } else {
      val extended = block.including(definition)
      if extended.missing.nonEmpty then {
        (copy(pending = Some(extended)), None)
      } else {
        val declaration = Declaration.MutualDefinitionDeclaration(extended.all.map(extended.definitions))
        copy(pending = None).emitted(ReplayTask.Admit(declaration))
      }
    }
  }

  /** The first quotient constant declares the quotient package; each must be the kernel's own. */
  private def readQuotient(quotient: ConstantInfo.Quotient): (ReplayReader, Option[ReplayNode]) = {
    if !quotientDeclared then copy(quotientDeclared = true).emitted(ReplayTask.DeclareQuotient(quotient))
    else if Quotient.constants.contains(quotient) then (this, None)
    else emitted(ReplayTask.Reject(ReplayError.NonCanonicalQuotient(quotient.name)))
  }

  /**
   * A mutual block becomes the declaration of its types with the constructors each lists; the
   * constants the kernel derives from it must be exactly the exported ones, so an exported
   * constructor that no type lists is reported as not derived.
   */
  private def readBlock(block: SourceDeclaration.InductiveBlock): (ReplayReader, Option[ReplayNode]) = {
    val exported: Vector[ConstantInfo] = block.types ++ block.constructors ++ block.recursors
    val constructors = block.constructors.map(constructor => constructor.name -> constructor).toMap
    val task = for {
      first <- Result.fromOption(block.types.headOption, StreamProblem.EmptyBlock)
      _ <- Duplicates.first(exported.map(_.name)).fold(Result.Ok(()))(name =>
        Result.Err(StreamProblem.DuplicateConstant(name))
      )
      types <- Result.traverse(block.types)(inductiveType(_, constructors))
    } yield {
      val declaration =
        new Declaration.InductiveDeclaration(first.levelParams, first.parameterCount, types.toList, first.isUnsafe)
      ReplayTask.AdmitBlock(declaration, exported)
    }
    task match {
      case Result.Ok(admission) => emitted(admission)
      case Result.Err(problem) => rejected(problem)
    }
  }

  private def inductiveType(
    inductive: ConstantInfo.Inductive,
    constructors: Map[Name, ConstantInfo.Constructor]
  ): Result[InductiveType, StreamProblem] = {
    Result
      .traverse(inductive.constructors) { name =>
        constructors.get(name) match {
          case Some(constructor) => Result.Ok(ConstructorType(name, constructor.tpe))
          case None => Result.Err(StreamProblem.UnexportedConstructor(name))
        }
      }
      .map(listed => InductiveType(inductive.name, inductive.tpe, listed.toList))
  }
}

private[replay] object ReplayReader {
  val initial: ReplayReader = ReplayReader(EnvironmentHistory.empty, None, quotientDeclared = false)
}
