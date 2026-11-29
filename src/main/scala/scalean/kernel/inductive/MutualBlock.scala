package scalean.kernel.inductive

import scala.annotation.tailrec

import scalean.kernel.contract.{Admissibility, Admission, InductiveError, KernelConfig, KernelScope}
import scalean.kernel.environment.{
  ConstantInfo,
  ConstantVal,
  ConstructorType,
  Declaration,
  DefinitionSafety,
  Environment,
  InductiveType,
  RecursorRule
}
import scalean.kernel.inductive.InductiveDeclarations.invalid
import scalean.kernel.term.{BinderInfo, Expr, KnownNames, Level, LevelOrder, Local, LocalSupply, Name}
import scalean.kernel.typing.{Session, SyntacticView}

/**
 * A mutual block of inductive types without nested occurrences: its checks and the constants it
 * derives (the reference's `add_inductive_fn`). The phases run in the reference's order, each in a
 * session over the environment extended by the constants of the phases before it.
 *
 * @param nestedCount how many of the declaration's types are auxiliary types standing for nested occurrences
 */
final private[inductive] class MutualBlock(
  base: Environment,
  config: KernelConfig,
  locals: LocalSupply,
  declaration: Declaration.InductiveDeclaration,
  nestedCount: Int
)(using scope: KernelScope) {
  private val levelParams: List[Name] = declaration.levelParams
  private val parameterCount: Int = declaration.parameterCount
  private val types: Vector[InductiveType] = declaration.types.toVector
  private val isUnsafe: Boolean = declaration.isUnsafe
  private val levels: List[Level] = levelParams.map(Level.Param(_))
  private val typeConstants: Vector[Expr] = types.map(inductiveType => Expr.Const(inductiveType.name, levels))
  private val typeNames: Set[Name] = types.map(_.name).toSet
  private val safety: DefinitionSafety = DefinitionSafety.of(isUnsafe)

  /** The block's types, then their constructors, then their recursors, each phase checked. */
  def admit(): Admission = {
    val shape = checkTypes()
    val inductives = inductiveConstants(shape)
    val withTypes = Admissibility.declare(base, inductives)
    checkConstructors(shape, withTypes)
    val constructors = constructorConstants
    val withConstructors = Admissibility.declare(withTypes, constructors)
    val premises = recursorPremises(shape, session(withConstructors, levelParams))
    val recursors = recursorConstants(shape, premises)
    val withRecursors = Admissibility.declare(withConstructors, recursors)
    checkRecursors(shape, premises, recursors, withRecursors)
    Admission(withRecursors, inductives ++ constructors ++ recursors)
  }

  private def session(snapshot: Environment, universeParams: List[Name]): SyntacticView = {
    SyntacticView(Session(snapshot, config, locals, safety, universeParams))
  }

  /** A fresh local for the binder of `pi`, typed without annotations (`mk_local_decl_for`). */
  private def local(pi: Expr.Pi): Local = locals.fresh(pi.name, pi.domain.consumeTypeAnnotations, pi.info)

  /** A fresh local typed without annotations (`mk_local_decl`). */
  private def local(name: Name, tpe: Expr): Local = locals.fresh(name, tpe.consumeTypeAnnotations, BinderInfo.Default)

  /**
   * Opens the Π binders of a type, in weak head normal form before each binder: the first
   * `leading.size` binders are instantiated with `leading`, the others with fresh locals.
   */
  private def telescope(tpe: Expr, leading: Vector[Expr], checker: SyntacticView): (Vector[Local], Expr) = {
    @tailrec
    def openFrom(current: Expr, position: Int, opened: Vector[Local]): (Vector[Local], Expr) = {
      checker.whnf(current) match {
        case pi: Expr.Pi if position < leading.size =>
          openFrom(pi.body.instantiateOne(leading(position)), position + 1, opened)
        case pi: Expr.Pi => {
          val binder = local(pi)
          openFrom(pi.body.instantiateOne(binder.toExpr), position + 1, opened :+ binder)
        }
        case body => (opened, body)
      }
    }
    openFrom(tpe, 0, Vector.empty)
  }

  /** The declared domains of the Π binders of a type, outermost first. */
  private def domains(tpe: Expr): Vector[Expr] = {
    @tailrec
    def collect(current: Expr, found: Vector[Expr]): Vector[Expr] = current match {
      case Expr.Pi(_, domain, body, _) => collect(body, found :+ domain)
      case _ => found
    }
    collect(tpe, Vector.empty)
  }

  // Types

  /** What the types establish: the parameters as locals, each type's number of indices, their universe. */
  final private case class Shape(parameters: Vector[Local], indexCounts: Vector[Int], resultLevel: Level) {
    val parameterTerms: Vector[Expr] = parameters.map(_.toExpr)
  }

  /** Each type is well typed, starts with the block's parameters, and lives in the block's universe. */
  private def checkTypes(): Shape = {
    val checker = session(base, levelParams)
    types.foreach(inductiveType => checker.check(inductiveType.tpe))
    val first = types.head
    val (firstBinders, firstSort) = telescope(first.tpe, Vector.empty, checker)
    if firstBinders.size < parameterCount then invalid(InductiveError.ParameterCountMismatch(first.name))
    val parameters = firstBinders.take(parameterCount)
    val resultLevel = checker.ensureSort(firstSort).level
    val laterIndexCounts = types.tail.map { inductiveType =>
      val (indices, sort) =
        telescope(instantiateBlockParameters(inductiveType, parameters, checker), Vector.empty, checker)
      if !LevelOrder.isEquivalent(checker.ensureSort(sort).level, resultLevel) then {
        invalid(InductiveError.UniverseMismatch(inductiveType.name))
      }
      indices.size
    }
    Shape(parameters, (firstBinders.size - parameterCount) +: laterIndexCounts, resultLevel)
  }

  /** The type with its parameters instantiated, each parameter's type being the block parameter's. */
  private def instantiateBlockParameters(
    inductiveType: InductiveType,
    parameters: Vector[Local],
    checker: SyntacticView
  ): Expr = {
    parameters.foldLeft(inductiveType.tpe) { (tpe, parameter) =>
      checker.whnf(tpe) match {
        case Expr.Pi(_, domain, body, _) => {
          if !checker.isDefEq(domain, parameter.tpe) then invalid(InductiveError.ParameterMismatch(inductiveType.name))
          body.instantiateOne(parameter.toExpr)
        }
        case _ => invalid(InductiveError.ParameterCountMismatch(inductiveType.name))
      }
    }
  }

  private def constructorDomains: Iterator[Expr] = {
    types.iterator.flatMap(_.constructors).flatMap(constructor => domains(constructor.tpe))
  }

  /** Some constructor has an argument whose type mentions a block type (`is_rec`). */
  private def isRecursive: Boolean = constructorDomains.exists(mentionsBlockType)

  /** Some constructor has an argument of a function type that mentions a block type (`is_reflexive`). */
  private def isReflexive: Boolean = {
    constructorDomains.exists(domain => domain.isInstanceOf[Expr.Pi] && mentionsBlockType(domain))
  }

  private def inductiveConstants(shape: Shape): Vector[ConstantInfo.Inductive] = {
    val all = types.map(_.name).toList
    val (recursive, reflexive) = (isRecursive, isReflexive)
    types.zip(shape.indexCounts).map { (inductiveType, indexCount) =>
      ConstantInfo.Inductive(
        ConstantVal(inductiveType.name, levelParams, inductiveType.tpe),
        parameterCount,
        indexCount,
        all,
        inductiveType.constructors.map(_.name),
        nestedCount,
        recursive,
        isUnsafe,
        reflexive
      )
    }
  }

  // Constructors

  private def mentionsBlockType(term: Expr): Boolean = term.mentionsConstant(typeNames.contains)

  /** `term` is block type `index` applied to the parameters and to indices that mention no block type. */
  private def isValidTypeApplication(shape: Shape, term: Expr, index: Int): Boolean = {
    val arguments = term.arguments
    term.head == typeConstants(index) &&
    arguments.size == parameterCount + shape.indexCounts(index) &&
    arguments.take(parameterCount) == shape.parameterTerms &&
    !arguments.drop(parameterCount).exists(mentionsBlockType)
  }

  private def validTypeApplication(shape: Shape, term: Expr): Option[Int] = {
    types.indices.find(isValidTypeApplication(shape, term, _))
  }

  /** The block type and the index arguments of a valid application of a block type. */
  private def typeAndIndices(shape: Shape, term: Expr): (Int, Vector[Expr]) = {
    val index = validTypeApplication(shape, term).getOrElse {
      throw new IllegalStateException(s"not an application of a block type: $term")
    }
    (index, term.arguments.drop(parameterCount))
  }

  /**
   * Strict positivity of a field type (`check_positivity`): after `whnf`, a block type occurs only as
   * the result of a Π whose domains mention no block type.
   */
  @tailrec
  private def checkPositivity(
    shape: Shape,
    fieldType: Expr,
    constructor: Name,
    argument: Int,
    checker: SyntacticView
  ): Unit = {
    val reduced = checker.whnf(fieldType)
    if mentionsBlockType(reduced) then {
      reduced match {
        case pi: Expr.Pi => {
          if mentionsBlockType(pi.domain) then invalid(InductiveError.NonPositiveOccurrence(constructor, argument))
          checkPositivity(shape, pi.body.instantiateOne(local(pi).toExpr), constructor, argument, checker)
        }
        case _ => {
          if validTypeApplication(shape, reduced).isEmpty then
            invalid(InductiveError.InvalidOccurrence(constructor, argument))
        }
      }
    }
  }

  /** Each constructor is well typed and returns its type (`check_constructors`), where the types are declared. */
  private def checkConstructors(shape: Shape, environment: Environment): Unit = {
    val checker = session(environment, levelParams)
    types.zipWithIndex.foreach { (inductiveType, typeIndex) =>
      inductiveType.constructors.foreach { constructor =>
        checker.check(constructor.tpe)
        val result = checkConstructorArguments(shape, constructor, checker)
        if !isValidTypeApplication(shape, result, typeIndex) then
          invalid(InductiveError.InvalidReturnType(constructor.name))
      }
    }
  }

  /**
   * Walks the Π binders of a constructor type: the parameters are the block's, and each field's
   * type lives in the block's universe (unless the types are propositions) and is positive.
   * Returns the type after the binders.
   */
  private def checkConstructorArguments(shape: Shape, constructor: ConstructorType, checker: SyntacticView): Expr = {
    @tailrec
    def walk(current: Expr, position: Int): Expr = current match {
      case pi: Expr.Pi if position < parameterCount => {
        if !checker.isDefEq(pi.domain, shape.parameters(position).tpe) then {
          invalid(InductiveError.ConstructorParameterMismatch(constructor.name, position))
        }
        walk(pi.body.instantiateOne(shape.parameterTerms(position)), position + 1)
      }
      case pi: Expr.Pi => {
        val fieldLevel = checker.sortOf(pi.domain).level
        if !(LevelOrder.isGeq(shape.resultLevel, fieldLevel) || shape.resultLevel.isAlwaysZero) then {
          invalid(InductiveError.FieldUniverseTooLarge(constructor.name, position))
        }
        if !isUnsafe then checkPositivity(shape, pi.domain, constructor.name, position, checker)
        walk(pi.body.instantiateOne(local(pi).toExpr), position + 1)
      }
      case result => result
    }
    walk(constructor.tpe, 0)
  }

  private def constructorConstants: Vector[ConstantInfo.Constructor] = {
    types.flatMap { inductiveType =>
      inductiveType.constructors.zipWithIndex.map { (constructor, index) =>
        ConstantInfo.Constructor(
          ConstantVal(constructor.name, levelParams, constructor.tpe),
          inductiveType.name,
          index,
          parameterCount,
          domains(constructor.tpe).size - parameterCount,
          isUnsafe
        )
      }
    }
  }

  // Recursors

  /** A field of an opened constructor: its local, its declared type, and its induction hypothesis if it is recursive. */
  final private case class Field(local: Local, declaredType: Expr, hypothesis: Option[Hypothesis])

  /**
   * A constructor type opened by its Π binders, its parameters instantiated with the block's: its
   * fields, and the block type and index arguments of its result.
   */
  final private case class OpenedConstructor(name: Name, fields: Vector[Field], target: Int, indices: Vector[Expr]) {
    def fieldLocals: Vector[Local] = fields.map(_.local)

    def hypotheses: Vector[Hypothesis] = fields.flatMap(_.hypothesis)
  }

  /**
   * A field is recursive when its declared type, after its Π binders in weak head normal form, is
   * an application of a block type (`is_rec_argument`); those binders and that application make up
   * its induction hypothesis.
   */
  private def hypothesisFor(
    shape: Shape,
    field: Local,
    declaredType: Expr,
    checker: SyntacticView
  ): Option[Hypothesis] = {
    val (binders, target) = telescope(declaredType, Vector.empty, checker)
    validTypeApplication(shape, target).map(index =>
      Hypothesis(field, binders, index, target.arguments.drop(parameterCount))
    )
  }

  private def openConstructor(shape: Shape, constructor: ConstructorType, checker: SyntacticView): OpenedConstructor = {
    @tailrec
    def walk(current: Expr, position: Int, fields: Vector[Field]): OpenedConstructor = current match {
      case pi: Expr.Pi if position < parameterCount => {
        walk(pi.body.instantiateOne(shape.parameterTerms(position)), position + 1, fields)
      }
      case pi: Expr.Pi => {
        val field = local(pi)
        val opened = Field(field, pi.domain, hypothesisFor(shape, field, pi.domain, checker))
        walk(pi.body.instantiateOne(field.toExpr), position + 1, fields :+ opened)
      }
      case result => {
        val (target, indices) = typeAndIndices(shape, result)
        OpenedConstructor(constructor.name, fields, target, indices)
      }
    }
    walk(constructor.tpe, 0, Vector.empty)
  }

  /** `c p⃗ f⃗`: the constructor applied to the block's parameters and to its fields. */
  private def introduction(shape: Shape, constructor: OpenedConstructor): Expr = {
    Expr.applications(
      Expr.Const(constructor.name, levels),
      shape.parameterTerms ++ constructor.fieldLocals.map(_.toExpr)
    )
  }

  /**
   * Whether the recursor eliminates only into `Prop` (`elim_only_at_universe_zero`): the types may
   * be propositions, and the block is mutual, has several constructors, or has one constructor
   * with a field that is not a proof and does not occur among the arguments of its result type.
   */
  private def eliminatesOnlyIntoProp(shape: Shape, checker: SyntacticView): Boolean = {
    if shape.resultLevel.isNeverZero then {
      false
    } else if types.size > 1 then {
      true
    } else {
      types.head.constructors match {
        case Nil => false
        case List(constructor) => {
          val opened = openConstructor(shape, constructor, checker)
          opened.fields.exists { field =>
            !checker.sortOf(field.declaredType).level.isAlwaysZero && !opened.indices.contains(field.local.toExpr)
          }
        }
        case _ => true
      }
    }
  }

  /** `u`, or the first of `u_1`, `u_2`, … that is not a universe parameter of the block. */
  private def eliminationUniverse: Name = {
    @tailrec
    def firstFree(candidate: Name, nextIndex: Int): Name = {
      if levelParams.contains(candidate) then {
        firstFree(KnownNames.eliminationUniverse.withIndexSuffix(nextIndex), nextIndex + 1)
      } else {
        candidate
      }
    }
    firstFree(KnownNames.eliminationUniverse, 1)
  }

  /** A single proposition with one constructor without fields: its recursor reduces by K. */
  private def isKTarget(shape: Shape): Boolean = {
    types.size == 1 &&
    shape.resultLevel.isAlwaysZero &&
    types.head.constructors.size == 1 &&
    domains(types.head.constructors.head.tpe).size == parameterCount
  }

  /** For a recursive field `f : (x⃗ : X⃗) → T p⃗ i⃗`: the binders `x⃗`, the block type `T` and `i⃗`. */
  final private case class Hypothesis(field: Local, binders: Vector[Local], target: Int, indices: Vector[Expr]) {
    def appliedField: Expr = Expr.applications(field.toExpr, binders.map(_.toExpr))
  }

  /** The minor premise of a constructor, with the induction hypotheses of its recursive fields. */
  final private case class Minor(constructor: OpenedConstructor, hypotheses: Vector[Hypothesis], premise: Local)

  /** The indices and the major premise of one type's recursor. */
  final private case class Major(indices: Vector[Local], premise: Local)

  /** The premises the block's recursors share, and each type's indices and major premise (`mk_rec_infos`). */
  final private case class Premises(
    parameters: Vector[Local],
    eliminationLevel: Level,
    motives: Vector[Local],
    minors: Vector[Vector[Minor]],
    majors: Vector[Major]
  ) {
    val universeParams: List[Name] = eliminationLevel match {
      case Level.Param(name) => name :: levelParams
      case _ => levelParams
    }

    val minorPremises: Vector[Local] = minors.flatten.map(_.premise)

    /** The binders every recursor and rule starts with: parameters, motives, minor premises. */
    val prefix: Vector[Local] = parameters ++ motives ++ minorPremises

    def recursorName(index: Int): Name = KnownNames.recursorOf(types(index).name)

    def recursor(index: Int): Expr = Expr.Const(recursorName(index), universeParams.map(Level.Param(_)))
  }

  private def recursorPremises(shape: Shape, checker: SyntacticView): Premises = {
    val eliminationLevel = {
      if eliminatesOnlyIntoProp(shape, checker) then Level.Zero else Level.Param(eliminationUniverse)
    }
    val majors = types.indices.toVector.map { index =>
      val (indices, _) = telescope(types(index).tpe, shape.parameterTerms, checker)
      val majorType = Expr.applications(typeConstants(index), shape.parameterTerms ++ indices.map(_.toExpr))
      Major(indices, local(KnownNames.majorPremise, majorType))
    }
    val motives = majors.zipWithIndex.map { (major, index) =>
      val name = if types.size > 1 then KnownNames.motive.withIndexSuffix(index + 1) else KnownNames.motive
      local(name, Expr.pis(major.indices :+ major.premise, Expr.Sort(eliminationLevel)))
    }
    val minors = types.map { inductiveType =>
      inductiveType.constructors.toVector.map { constructor =>
        minor(shape, inductiveType.name, openConstructor(shape, constructor, checker), motives)
      }
    }
    Premises(shape.parameters, eliminationLevel, motives, minors, majors)
  }

  /*
   * The minor premise of a constructor c of T with fields f⃗ and result type T p⃗ j⃗:
   *
   *   (f⃗ : F⃗) → (ih : (x⃗ : X⃗) → motive_T′ i⃗ (f x⃗))… → motive_T j⃗ (c p⃗ f⃗)
   *
   * with one induction hypothesis per recursive field f : (x⃗ : X⃗) → T′ p⃗ i⃗.
   */
  private def minor(
    shape: Shape,
    typeName: Name,
    constructor: OpenedConstructor,
    motives: Vector[Local]
  ): Minor = {
    val hypotheses = constructor.hypotheses
    val hypothesisLocals = hypotheses.map { hypothesis =>
      val motive = Expr.applications(motives(hypothesis.target).toExpr, hypothesis.indices)
      val name = hypothesis.field.name.withSuffix(KnownNames.inductionHypothesisSuffix)
      local(name, Expr.pis(hypothesis.binders, Expr.App(motive, hypothesis.appliedField)))
    }
    val motive = Expr.applications(motives(constructor.target).toExpr, constructor.indices)
    val conclusion = Expr.App(motive, introduction(shape, constructor))
    val premiseType = Expr.pis(constructor.fieldLocals ++ hypothesisLocals, conclusion)
    Minor(constructor, hypotheses, local(constructor.name.replacePrefix(typeName, Name.Anonymous), premiseType))
  }

  /*
   * T.rec : (p⃗) → (motives) → (minors) → (i⃗) → (t : T p⃗ i⃗) → motive_T i⃗ t
   *
   * with one rule per constructor c of T, its induction hypotheses being
   * fun x⃗ => T′.rec p⃗ motives minors i⃗ (f x⃗):
   *
   *   fun p⃗ motives minors f⃗ => minor_c f⃗ ih…
   */
  private def recursorConstants(shape: Shape, premises: Premises): Vector[ConstantInfo.Recursor] = {
    val prefix = premises.prefix
    val prefixTerms = prefix.map(_.toExpr)
    types.indices.toVector.map { index =>
      val major = premises.majors(index)
      val motive = Expr.applications(premises.motives(index).toExpr, major.indices.map(_.toExpr))
      val recursorType = Expr.pis(prefix ++ major.indices :+ major.premise, Expr.App(motive, major.premise.toExpr))
      val rules = premises.minors(index).map { minor =>
        val hypotheses = minor.hypotheses.map { hypothesis =>
          val call = Expr.applications(premises.recursor(hypothesis.target), prefixTerms ++ hypothesis.indices)
          Expr.lambdas(hypothesis.binders, Expr.App(call, hypothesis.appliedField))
        }
        val fields = minor.constructor.fieldLocals
        val body = Expr.applications(minor.premise.toExpr, fields.map(_.toExpr) ++ hypotheses)
        RecursorRule(minor.constructor.name, fields.size, Expr.lambdas(prefix ++ fields, body))
      }
      ConstantInfo.Recursor(
        ConstantVal(premises.recursorName(index), premises.universeParams, recursorType),
        types.map(_.name).toList,
        parameterCount,
        major.indices.size,
        premises.motives.size,
        premises.minorPremises.size,
        rules.toList,
        isKTarget(shape),
        isUnsafe
      )
    }
  }

  /**
   * The recursor types are well typed, and every rule preserves types: `T.rec p⃗ motives minors j⃗
   * (c p⃗ f⃗)` and its weak head normal form have equal types (`check_recursors`).
   */
  private def checkRecursors(
    shape: Shape,
    premises: Premises,
    recursors: Vector[ConstantInfo.Recursor],
    environment: Environment
  ): Unit = {
    val checker = session(environment, premises.universeParams)
    val prefixTerms = premises.prefix.map(_.toExpr)
    recursors.zipWithIndex.foreach { (recursor, index) =>
      checker.check(recursor.tpe)
      premises.minors(index).foreach { minor =>
        val application = Expr.applications(premises.recursor(index), prefixTerms ++ minor.constructor.indices)
        val left = Expr.App(application, introduction(shape, minor.constructor))
        if !checker.isDefEq(checker.infer(checker.whnf(left)), checker.infer(left)) then {
          invalid(InductiveError.RecursorNotTypePreserving(minor.constructor.name))
        }
      }
    }
  }
}
