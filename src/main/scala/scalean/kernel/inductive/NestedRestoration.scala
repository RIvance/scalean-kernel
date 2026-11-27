package scalean.kernel.inductive

import scala.annotation.tailrec

import scalean.kernel.contract.{Admissibility, KernelConfig, KernelScope}
import scalean.kernel.environment.{ConstantInfo, ConstantVal, Declaration, DefinitionSafety, Environment, RecursorRule}
import scalean.kernel.term.{BinderKind, Expr, KnownNames, Local, LocalSupply, Name}
import scalean.kernel.typing.TypeChecker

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
  private val safety: DefinitionSafety = if declaration.isUnsafe then DefinitionSafety.Unsafe else DefinitionSafety.Safe

  private val auxiliaryTypes: Map[Name, Auxiliary] =
    block.auxiliaries.map(auxiliary => auxiliary.name -> auxiliary).toMap

  /** The auxiliary type of each constructor of an auxiliary type. */
  private val auxiliaryConstructors: Map[Name, Auxiliary] = {
    block.types.flatMap { inductiveType =>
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
   * The declared types, their constructors, and the recursors (the declared types' first) with
   * the auxiliary types restored, checked in the environment they extend.
   */
  def restore(constants: BlockConstants): Vector[ConstantInfo] = {
    val declared = declaredNames.toSet
    val inductives = constants.inductives.filter(inductive => declared.contains(inductive.name)).map { inductive =>
      val restored: ConstantInfo.Inductive = inductive.copy(all = declaredNames)
      restored
    }
    val constructors =
      constants.constructors.filter(constructor => declared.contains(constructor.inductive)).map { constructor =>
        val restored: ConstantInfo.Constructor =
          constructor.copy(value = constructor.value.copy(tpe = restore(constructor.tpe, Map.empty)))
        restored
      }
    val recursors = constants.recursors.map(restoreRecursor)
    val restored = inductives ++ constructors ++ recursors
    val extended = Admissibility.declare(environment, restored)
    checkNestedOccurrences(extended)
    checkRestored(extended, constructors, recursors)
    restored
  }

  private def session(environment: Environment, universeParams: List[Name]): TypeChecker = {
    TypeChecker(environment, config, locals, safety, universeParams)
  }

  private def restoreRecursor(recursor: ConstantInfo.Recursor): ConstantInfo.Recursor = {
    val renamed = recursorNames.get(recursor.name)
    val rules = recursor.rules.map { rule =>
      val constructor = if renamed.isDefined then restoreConstructorName(rule.constructor) else rule.constructor
      RecursorRule(constructor, rule.fieldCount, restore(rule.rhs, recursorNames))
    }
    val value =
      ConstantVal(renamed.getOrElse(recursor.name), recursor.levelParams, restore(recursor.tpe, recursorNames))
    recursor.copy(value = value, all = declaredNames, rules = rules)
  }

  /** `_nested.I_k.c` becomes `I.c`. */
  private def restoreConstructorName(constructor: Name): Name = {
    val auxiliary = auxiliaryConstructors.getOrElse(
      constructor, {
        throw new IllegalStateException(s"$constructor is not a constructor of an auxiliary type")
      }
    )
    constructor.replacePrefix(auxiliary.name, auxiliary.inductive.name)
  }

  /**
   * A generated term, a Π or λ over the block's parameters, with auxiliary types, their
   * constructors and the recursors named in `renaming` replaced (`restore_nested`).
   */
  private def restore(term: Expr, renaming: Map[Name, Name]): Expr = {
    val kind = if term.isInstanceOf[Expr.Pi] then BinderKind.Pi else BinderKind.Lambda
    val (binders, body) = openParameters(term)
    val parameters = binders.map(_.toExpr)
    val restored = body.rewrite((subterm, _) => restoreSubterm(subterm, parameters, renaming))
    Expr.bind(binders, restored, kind, dropUnusedLets = false)
  }

  private def openParameters(term: Expr): (Vector[Local], Expr) = {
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
          case Expr.Lambda(name, domain, body, info) => {
            val parameter = locals.fresh(name, domain, info)
            openFrom(body.instantiateOne(parameter.toExpr), opened :+ parameter)
          }
          case _ => throw new IllegalStateException(s"a generated term does not bind the block's parameters: $term")
        }
      }
    }
    openFrom(term, Vector.empty)
  }

  /** An auxiliary occurrence, over the block's parameters, moved to the given parameters. */
  private def specialised(term: Expr, parameters: Vector[Expr]): Expr = {
    term.abstractOver(block.parameters).instantiateReversed(parameters)
  }

  /** The arguments of an application of an auxiliary type or constructor after the parameters. */
  private def afterParameters(application: Expr): Vector[Expr] = {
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
            Expr.applications(specialised(auxiliary.occurrence, parameters), afterParameters(subterm))
          }
          asType.orElse(auxiliaryConstructors.get(head.name).map { auxiliary =>
            val constructor =
              Expr.Const(head.name.replacePrefix(auxiliary.name, auxiliary.inductive.name), auxiliary.inductive.levels)
            val nestedParameters = auxiliary.parameterArguments.map(specialised(_, parameters))
            Expr.applications(constructor, nestedParameters ++ afterParameters(subterm))
          })
        }
      }
    }
  }

  /** The nested occurrences `I D⃗` are well typed: `D⃗` occurs in no constant of the auxiliary block. */
  private def checkNestedOccurrences(extended: Environment): Unit = {
    val checker = session(extended, declaration.levelParams)
    block.auxiliaries.foreach(auxiliary => checker.check(auxiliary.occurrence))
  }

  /** The restored constructor types, recursor types and rules are well typed in the extended environment. */
  private def checkRestored(
    extended: Environment,
    constructors: Vector[ConstantInfo.Constructor],
    recursors: Vector[ConstantInfo.Recursor]
  ): Unit = {
    val checker = session(extended, declaration.levelParams)
    constructors.foreach(constructor => checker.check(constructor.tpe))
    recursors.foreach { recursor =>
      val recursorChecker = session(extended, recursor.levelParams)
      recursorChecker.check(recursor.tpe)
      recursor.rules.foreach(rule => recursorChecker.check(rule.rhs))
    }
  }
}
