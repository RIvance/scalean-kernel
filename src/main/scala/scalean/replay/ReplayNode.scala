package scalean.replay

import scalean.kernel.Kernel
import scalean.kernel.contract.{Admission, KernelConfig}
import scalean.kernel.environment.{ConstantInfo, ConstantVal, Declaration, Environment}
import scalean.kernel.quotient.Quotient
import scalean.kernel.term.{Expr, Name}
import scalean.source.SourceError
import scalean.util.Result

/**
 * One admission of a replay. Positions number the admissions in the order a sequential replay
 * makes them; `dependencies` are the positions of the nodes that declare the constants the node's
 * terms mention, all earlier than the node itself.
 */
final private[replay] case class ReplayNode(position: Int, task: ReplayTask, dependencies: Set[Int])

/** What checking a node does, in the environment of the declarations before it. */
private[replay] enum ReplayTask {

  /** Admits an axiom, a definition, a theorem, an opaque constant or a mutual block of definitions. */
  case Admit(declaration: Declaration)

  /** Admits an inductive block; the constants the kernel derives must be exactly the exported ones. */
  case AdmitBlock(declaration: Declaration.InductiveDeclaration, exported: Vector[ConstantInfo])

  /** Declares the quotient package, whose constant `constant`, the first one of the source, must be. */
  case DeclareQuotient(constant: ConstantInfo.Quotient)

  /** A problem of the declaration stream, found when the node was read. */
  case Reject(error: ReplayError)

  /** The declaration the node admits; a node that rejects is concluded when it is read and admits none. */
  def admitted: Option[Declaration] = this match {
    case Admit(declaration) => Some(declaration)
    case AdmitBlock(declaration, _) => Some(declaration)
    case DeclareQuotient(_) => Some(Declaration.QuotientDeclaration)
    case Reject(_) => None
  }

  /** The constants the node declares, as exported. */
  def constants: Vector[ConstantInfo] = this match {
    case Admit(declaration) => declaration.statedConstants.toVector
    case AdmitBlock(_, exported) => exported
    case DeclareQuotient(_) => Quotient.constants.toVector
    case Reject(_) => Vector.empty
  }

  /** The names of the constants that checking the node may consult besides its own. */
  def mentions: Set[Name] = this match {
    case Admit(declaration) => Expr.references(declaration.terms)
    case AdmitBlock(declaration, _) => Expr.references(declaration.terms)
    case DeclareQuotient(_) => Quotient.prerequisites.toSet
    case Reject(_) => Set.empty
  }

  /** Checks the node in `environment`, the environment of the declarations before it. */
  def check(environment: Environment, config: KernelConfig): Result[Unit, ReplayError] = this match {
    case Admit(declaration) => ReplayTask.admit(declaration, environment, config).map(_ => ())
    case AdmitBlock(declaration, exported) => {
      ReplayTask.admit(declaration, environment, config).flatMap { admission =>
        ReplayTask.verifyDerived(exported, admission.constants)
      }
    }
    case DeclareQuotient(constant) => {
      ReplayTask.admit(Declaration.QuotientDeclaration, environment, config).flatMap { _ =>
        if Quotient.constants.contains(constant) then Result.Ok(())
        else Result.Err(ReplayError.NonCanonicalQuotient(constant.name))
      }
    }
    case Reject(error) => Result.Err(error)
  }
}

private[replay] object ReplayTask {
  private def admit(
    declaration: Declaration,
    environment: Environment,
    config: KernelConfig
  ): Result[Admission, ReplayError] = {
    Kernel.add(environment, declaration, config) match {
      case Result.Ok(admission) => Result.Ok(admission)
      case Result.Err(error) => Result.Err(ReplayError.Rejected(declaration.displayName, error))
    }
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

/** How checking a node ended. */
private[replay] enum NodeOutcome {
  case Verified
  case Failed(error: ReplayError | SourceError)

  /** The check threw: a violated invariant, or exhausted memory or stack. */
  case Crashed(failure: Throwable)

  /** Whether the check exhausted the memory that every check running at the time shared. */
  def isMemoryExhaustion: Boolean = this match {
    case Crashed(_: OutOfMemoryError) => true
    case _ => false
  }
}

private[replay] object NodeOutcome {
  def of(result: Result[Unit, ReplayError]): NodeOutcome = result match {
    case Result.Ok(()) => Verified
    case Result.Err(error) => Failed(error)
  }
}
