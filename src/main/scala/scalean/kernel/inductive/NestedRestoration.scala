package scalean.kernel.inductive

import scalean.kernel.contract.{Admissibility, Admission, KernelConfig, KernelScope}
import scalean.kernel.environment.{ConstantInfo, ConstantVal, Declaration, DefinitionSafety, Environment, RecursorRule}
import scalean.kernel.term.{BinderKind, Expr, KnownNames, LocalSupply, Name}
import scalean.kernel.typing.{Session, SyntacticView}

/**
 * The constants of a declaration with nested occurrences, obtained from those of its auxiliary
 * block (the second half of the reference's `add_inductive`): auxiliary types and their
 * constructors become the nested occurrences they stand for again, and the recursors of the
 * auxiliary types are renamed `T.rec_1`, `T.rec_2`, … after the first declared type `T`.
 */
final private[inductive] class NestedRestoration(
  environment: Environment,
  config: KernelConfig,
  locals: LocalSupply,
  declaration: Declaration.InductiveDeclaration,
  block: AuxiliaryBlock
)(using scope: KernelScope) {
  private val parameterCount: Int = declaration.parameterCount
  private val declaredNames: List[Name] = declaration.types.map(_.name)
  private val safety: DefinitionSafety = DefinitionSafety.of(declaration.isUnsafe)

  private val auxiliaryTypes: Map[Name, Auxiliary] =
    block.auxiliaries.map(auxiliary => auxiliary.name -> auxiliary).toMap

  /** The auxiliary type of each constructor of an auxiliary type. */
  private val auxiliaryConstructors: Map[Name, Auxiliary] = {
    block.declaration.types.flatMap { inductiveType =>
      auxiliaryTypes.get(inductiveType.name).toList.flatMap { auxiliary =>
        inductiveType.constructors.map(constructor => constructor.name -> auxiliary)
      }
    }.toMap
  }

  private val recursorNames: Map[Name, Name] = {
    val first = KnownNames.recursorOf(declaredNames.head)
    block.auxiliaries.zipWithIndex.map { (auxiliary, index) =>
      KnownNames.recursorOf(auxiliary.name) -> first.withIndexSuffix(index + 1)
    }.toMap
  }

  /**
   * The declared types, their constructors, and the recursors (the declared types' first) with the
   * auxiliary types restored, checked in the environment they extend.
   */
  def restore(auxiliary: Admission): Admission = {
    val declared = declaredNames.toSet
    val inductives = auxiliary.constants.collect[ConstantInfo.Inductive] {
      case inductive: ConstantInfo.Inductive if declared.contains(inductive.name) => inductive.copy(all = declaredNames)
    }
    val constructors = auxiliary.constants.collect[ConstantInfo.Constructor] {
      case constructor: ConstantInfo.Constructor if declared.contains(constructor.inductive) => {
        constructor.copy(value = constructor.value.copy(tpe = restoreTerm(constructor.tpe, Map.empty)))
      }
    }
    val recursors = auxiliary.constants.collect { case recursor: ConstantInfo.Recursor => restoreRecursor(recursor) }
    val restored = inductives ++ constructors ++ recursors
    val extended = Admissibility.declare(environment, restored)
    checkRestored(extended, constructors, recursors)
    Admission(extended, restored)
  }

  private def session(snapshot: Environment, universeParams: List[Name]): SyntacticView = {
    SyntacticView(Session(snapshot, config, locals, safety, universeParams))
  }

  private def restoreRecursor(recursor: ConstantInfo.Recursor): ConstantInfo.Recursor = {
    val renamed = recursorNames.get(recursor.name)
    val rules = recursor.rules.map { rule =>
      val constructor = if renamed.isDefined then restoreConstructorName(rule.constructor) else rule.constructor
      RecursorRule(constructor, rule.fieldCount, restoreTerm(rule.rhs, recursorNames))
    }
    val value =
      ConstantVal(renamed.getOrElse(recursor.name), recursor.levelParams, restoreTerm(recursor.tpe, recursorNames))
    recursor.copy(value = value, all = declaredNames, rules = rules)
  }

  /** `_nested.I_k.c` becomes `I.c`. */
  private def restoreConstructorName(constructor: Name): Name = {
    val auxiliary = auxiliaryConstructors.get(constructor).getOrElse {
      throw new IllegalStateException(s"$constructor is not a constructor of an auxiliary type")
    }
    constructor.replacePrefix(auxiliary.name, auxiliary.inductive.name)
  }

  /**
   * A generated term, a Π or λ over the block's parameters, with auxiliary types, their
   * constructors and the recursors named in `renaming` replaced (`restore_nested`).
   */
  private def restoreTerm(term: Expr, renaming: Map[Name, Name]): Expr = {
    val kind = if term.isInstanceOf[Expr.Pi] then BinderKind.Pi else BinderKind.Lambda
    val (binders, body) = Parameters.open(term, parameterCount, kind, locals).getOrElse {
      throw new IllegalStateException(s"a generated term does not bind the block's parameters: $term")
    }
    val parameters = binders.map(_.toExpr)
    val restored = body.rewrite((subterm, _) => restoreSubterm(subterm, parameters, renaming))
    Expr.bind(binders, restored, kind, dropUnusedLets = false)
  }

  /** An auxiliary occurrence, over the block's parameters, moved to the given parameters. */
  private def specialised(term: Expr, parameters: Vector[Expr]): Expr = {
    term.abstractOver(block.parameters).instantiateReversed(parameters)
  }

  /** The arguments of an application of an auxiliary type or constructor after the parameters. */
  private def argumentsAfterParameters(application: Expr): Vector[Expr] = {
    val arguments = application.arguments
    if arguments.size < parameterCount then {
      throw new IllegalStateException(
        s"an auxiliary constant is applied to fewer arguments than parameters: $application"
      )
    }
    arguments.drop(parameterCount)
  }

  /*
   *   _nested.I_k A⃗ i⃗      ⇝ I D⃗[A⃗] i⃗
   *   _nested.I_k.c A⃗ f⃗    ⇝ I.c D⃗[A⃗] f⃗
   *   _nested.I_k.rec      ⇝ T.rec_j        (by `renaming`)
   */
  private def restoreSubterm(subterm: Expr, parameters: Vector[Expr], renaming: Map[Name, Name]): Option[Expr] = {
    subterm match {
      case Expr.Const(name, levels) if renaming.contains(name) => Some(Expr.Const(renaming(name), levels))
      case _ => {
        subterm.headConstant.flatMap { head =>
          val asType = auxiliaryTypes.get(head.name).map { auxiliary =>
            Expr.applications(specialised(auxiliary.occurrence, parameters), argumentsAfterParameters(subterm))
          }
          asType.orElse(auxiliaryConstructors.get(head.name).map { auxiliary =>
            val restoredName = head.name.replacePrefix(auxiliary.name, auxiliary.inductive.name)
            val nestedParameters = auxiliary.parameterArguments.map(specialised(_, parameters))
            Expr.applications(
              Expr.Const(restoredName, auxiliary.inductive.levels),
              nestedParameters ++ argumentsAfterParameters(subterm)
            )
          })
        }
      }
    }
  }

  /**
   * In the extended environment: the nested occurrences `I D⃗` are well typed (`D⃗` occurs in no
   * constant of the auxiliary block), and so are the restored constructor types, recursor types
   * and rules. The recursors share their universe parameters.
   */
  private def checkRestored(
    extended: Environment,
    constructors: Vector[ConstantInfo.Constructor],
    recursors: Vector[ConstantInfo.Recursor]
  ): Unit = {
    val checker = session(extended, declaration.levelParams)
    block.auxiliaries.foreach(auxiliary => checker.check(auxiliary.occurrence))
    constructors.foreach(constructor => checker.check(constructor.tpe))
    recursors.headOption.foreach { first =>
      val recursorChecker = session(extended, first.levelParams)
      recursors.foreach { recursor =>
        recursorChecker.check(recursor.tpe)
        recursor.rules.foreach(rule => recursorChecker.check(rule.rhs))
      }
    }
  }
}
