package scalean.kernel.inductive

import scala.annotation.tailrec

import scalean.kernel.contract.{InductiveError, KernelError, KernelScope}
import scalean.kernel.environment.{ConstantInfo, ConstructorType, Declaration, Environment, InductiveType}
import scalean.kernel.term.{Expr, KnownNames, Level, Local, LocalSupply, Name, Search}

/** An auxiliary type: `name` stands for the nested occurrence `inductive D⃗`, with `D⃗` over the block's parameters. */
final private[inductive] case class Auxiliary(name: Name, inductive: Expr.Const, parameterArguments: Vector[Expr]) {
  def occurrence: Expr = Expr.applications(inductive, parameterArguments)
}

/**
 * A declaration with its nested occurrences eliminated: the declared types followed by the
 * auxiliary types, whose occurrences are terms over `parameters`, the binders of the first
 * declared type's parameters.
 */
final private[inductive] case class AuxiliaryBlock(
  parameters: Vector[Local],
  types: Vector[InductiveType],
  auxiliaries: Vector[Auxiliary]
)

/**
 * Elimination of nested occurrences (the reference's `elim_nested_inductive_fn`). An occurrence
 * `I D⃗ i⃗` in a constructor type, where `I` is an inductive type of the environment whose parameter
 * arguments `D⃗` mention a type of the block, becomes `_nested.I_k A⃗ i⃗`, where `A⃗` are the
 * constructor's parameters and `_nested.I_k` is an auxiliary type: `I` specialised to `D⃗`. Every
 * type of `I`'s mutual block becomes an auxiliary type at once, and equal occurrences share them.
 * The constructors of the auxiliary types are processed in turn until no nested occurrence remains.
 *
 * The auxiliary types are named and ordered as the reference names and orders them: the order
 * fixes the order of the motives and minor premises of every generated recursor.
 */
final private[inductive] class NestedElimination(
  environment: Environment,
  declaration: Declaration.InductiveDeclaration,
  locals: LocalSupply
)(using scope: KernelScope) {
  private val parameterCount: Int = declaration.parameterCount
  private val levels: List[Level] = declaration.levelParams.map(Level.Param(_))

  private val parameters: Vector[Local] = {
    val first = declaration.types.head
    openParameters(first.name, first.tpe)._1
  }

  private val parameterTerms: Vector[Expr] = parameters.map(_.toExpr)

  def eliminate(): AuxiliaryBlock = {
    val finished = processFrom(0, Progress(declaration.types.toVector, Vector.empty, 1))
    AuxiliaryBlock(parameters, finished.types, finished.auxiliaries)
  }

  private def fail(error: InductiveError): Nothing = scope.fail(KernelError.InvalidInductive(error))

  /** The block so far, the auxiliary types among it, and the next index for an auxiliary name. */
  final private case class Progress(types: Vector[InductiveType], auxiliaries: Vector[Auxiliary], nextIndex: Int) {
    def auxiliaryFor(occurrence: Expr): Option[Name] = auxiliaries.find(_.occurrence == occurrence).map(_.name)
  }

  /** A nested occurrence `I D⃗ i⃗`: the inductive type `I`, the head constant, `D⃗` and `i⃗`. */
  final private case class Occurrence(
    inductive: ConstantInfo.Inductive,
    head: Expr.Const,
    parameterArguments: Vector[Expr],
    indexArguments: Vector[Expr]
  )

  @tailrec
  private def processFrom(position: Int, progress: Progress): Progress = {
    if position == progress.types.size then {
      progress
    } else {
      val inductiveType = progress.types(position)
      val start = (Vector.empty[ConstructorType], progress)
      val (constructors, advanced) = inductiveType.constructors.foldLeft(start) { (state, constructor) =>
        val (processed, current) = state
        val (tpe, next) = eliminateIn(constructor, current)
        (processed :+ constructor.copy(tpe = tpe), next)
      }
      val updated = inductiveType.copy(constructors = constructors.toList)
      processFrom(position + 1, advanced.copy(types = advanced.types.updated(position, updated)))
    }
  }

  /**
   * Opens the leading Π binders of a type that bind the block's parameters, keeping their names,
   * types and binder information (`get_params`).
   */
  private def openParameters(constant: Name, tpe: Expr): (Vector[Local], Expr) = {
    @tailrec
    def openFrom(current: Expr, opened: Vector[Local]): (Vector[Local], Expr) = {
      if opened.size == parameterCount then {
        (opened, current)
      } else {
        current match {
          case Expr.Pi(name, domain, body, info) => {
            val parameter = locals.fresh(name, domain, info)
            openFrom(body.instantiateOne(parameter.toExpr), opened :+ parameter)
          }
          case _ => fail(InductiveError.ParameterCountMismatch(constant))
        }
      }
    }
    openFrom(tpe, Vector.empty)
  }

  /**
   * The constructor type with its nested occurrences replaced, and the progress extended by the
   * auxiliary types of the new ones: the occurrences are collected top-down, registered in that
   * order, and replaced.
   */
  private def eliminateIn(constructor: ConstructorType, progress: Progress): (Expr, Progress) = {
    val (binders, body) = openParameters(constructor.name, constructor.tpe)
    val blockNames = progress.types.map(_.name).toSet
    val occurrences = body.collect { (subterm, _) =>
      nestedOccurrence(subterm, blockNames).fold(Search.Descend)(Search.Found(_))
    }
    val registered = occurrences.foldLeft(progress)(register(_, _, binders))
    val replaced = body.rewrite { (subterm, _) =>
      nestedOccurrence(subterm, blockNames).map { occurrence =>
        val auxiliary = registered.auxiliaryFor(keyOf(occurrence, binders)).getOrElse {
          throw new IllegalStateException(s"unregistered nested occurrence: $subterm")
        }
        Expr.applications(Expr.Const(auxiliary, levels), binders.map(_.toExpr) ++ occurrence.indexArguments)
      }
    }
    (Expr.pis(binders, replaced), registered)
  }

  /**
   * `term` as a nested occurrence (`is_nested_inductive_app`): an application of an inductive type
   * of the environment to at least its parameters, some parameter argument mentioning a block type.
   * Such an argument must be closed in the constructor type.
   */
  private def nestedOccurrence(term: Expr, blockNames: Set[Name]): Option[Occurrence] = {
    val occurrence = term match {
      case _: Expr.App => {
        for {
          head <- term.headConstant
          inductive <- environment.inductive(head.name)
          arguments = term.arguments
          if inductive.parameterCount <= arguments.size
          parameterArguments = arguments.take(inductive.parameterCount)
          if parameterArguments.exists(_.mentionsConstant(blockNames.contains))
        } yield Occurrence(inductive, head, parameterArguments, arguments.drop(inductive.parameterCount))
      }
      case _ => None
    }
    occurrence.foreach { found =>
      if found.parameterArguments.exists(_.hasLooseBVars) then {
        fail(InductiveError.NestedParameterWithLooseVariables(found.head.name))
      }
      if found.head.levels.length != found.inductive.levelParams.length then {
        scope.fail(KernelError.LevelArityMismatch(
          found.head.name,
          found.inductive.levelParams.length,
          found.head.levels.length
        ))
      }
    }
    occurrence
  }

  /** A term over a constructor's parameters, moved to the block's parameters (`replace_params`). */
  private def toBlockParameters(term: Expr, binders: Vector[Local]): Expr = {
    term.abstractOver(binders).instantiateReversed(parameterTerms)
  }

  /** The occurrence `I D⃗` over the block's parameters: the key of its auxiliary type. */
  private def keyOf(occurrence: Occurrence, binders: Vector[Local]): Expr = {
    toBlockParameters(Expr.applications(occurrence.head, occurrence.parameterArguments), binders)
  }

  /** Adds an auxiliary type for every type of the occurrence's mutual block, unless they exist. */
  private def register(progress: Progress, occurrence: Occurrence, binders: Vector[Local]): Progress = {
    if progress.auxiliaryFor(keyOf(occurrence, binders)).isDefined then {
      progress
    } else {
      occurrence.inductive.all.foldLeft(progress)((current, member) =>
        addAuxiliary(current, occurrence, member, binders)
      )
    }
  }

  /**
   * The auxiliary type for `member D⃗`, where `member` belongs to the mutual block of the
   * occurrence's type: its type and constructor types are the member's, specialised to `D⃗` and
   * bound over the constructor's parameters.
   */
  private def addAuxiliary(
    progress: Progress,
    occurrence: Occurrence,
    member: Name,
    binders: Vector[Local]
  ): Progress = {
    val (name, nextIndex) = uniqueName(KnownNames.nestedPrefix.append(member), progress.nextIndex)
    val memberLevels = occurrence.head.levels

    def specialised(constant: ConstantInfo): Expr = {
      val instantiated =
        instantiateParameters(constant.instantiateType(memberLevels), occurrence.parameterArguments, member)
      Expr.pis(binders, instantiated)
    }

    val memberType =
      environment.inductive(member).getOrElse(throw new IllegalStateException(s"$member is not inductive"))
    val constructors = memberType.constructors.map { constructorName =>
      val constructor = environment.find(constructorName).getOrElse {
        throw new IllegalStateException(s"undeclared constructor $constructorName")
      }
      ConstructorType(constructorName.replacePrefix(member, name), specialised(constructor))
    }
    val head: Expr.Const = Expr.Const(member, memberLevels)
    val auxiliary = Auxiliary(name, head, occurrence.parameterArguments.map(toBlockParameters(_, binders)))
    Progress(
      progress.types :+ InductiveType(name, specialised(memberType), constructors),
      progress.auxiliaries :+ auxiliary,
      nextIndex
    )
  }

  /** Strips the parameter binders of a type and instantiates them with `arguments` (`instantiate_pi_params`). */
  private def instantiateParameters(tpe: Expr, arguments: Vector[Expr], inductive: Name): Expr = {
    @tailrec
    def strip(current: Expr, remaining: Int): Expr = {
      if remaining == 0 then {
        current
      } else {
        current match {
          case Expr.Pi(_, _, body, _) => strip(body, remaining - 1)
          case _ => fail(InductiveError.IllFormedNestedOccurrence(inductive))
        }
      }
    }
    strip(tpe, arguments.size).instantiateReversed(arguments)
  }

  /** `base_k` for the first `k` from `index` that the environment does not declare (`mk_unique_name`). */
  @tailrec
  private def uniqueName(base: Name, index: Int): (Name, Int) = {
    val candidate = base.withIndexSuffix(index)
    if environment.contains(candidate) then uniqueName(base, index + 1) else (candidate, index + 1)
  }
}
