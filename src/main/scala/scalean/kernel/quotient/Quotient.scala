package scalean.kernel.quotient

import scalean.kernel.contract.QuotientError
import scalean.kernel.environment.{ConstantInfo, ConstantVal, Environment, QuotientKind}
import scalean.kernel.term.{BinderInfo, Expr, KnownNames, Level, Local, LocalSupply, Name}
import scalean.util.Result

/** The argument positions of a quotient eliminator: the function it applies and the value it takes apart. */
final case class QuotientElimination(functionPosition: Int, valuePosition: Int)

/**
 * The quotient package: its four constants, the `Eq` they presuppose, and their reduction rules
 *
 * {{{
 * Quot.lift f h (Quot.mk r a) x⃗ ⇝ f a x⃗        Quot.ind h (Quot.mk r a) x⃗ ⇝ h a x⃗
 * }}}
 */
object Quotient {

  /** The signatures of the four constants, built once with locals of a supply that is not kept. */
  private val canonical: PackageSignatures = Signatures(LocalSupply()).ofPackage

  /** The constants of the quotient declaration, in the reference kernel's order. */
  val constants: List[ConstantInfo.Quotient] = {
    val (u, v) = (KnownNames.quotientUniverse, KnownNames.quotientLiftUniverse)
    List(
      ConstantInfo.Quotient(ConstantVal(KnownNames.quot, List(u), canonical.quot.tpe), QuotientKind.Type),
      ConstantInfo.Quotient(ConstantVal(KnownNames.quotMk, List(u), canonical.mk.tpe), QuotientKind.Constructor),
      ConstantInfo.Quotient(
        ConstantVal(KnownNames.quotLift, List(u, v), canonical.lift.signature.tpe),
        QuotientKind.Lift
      ),
      ConstantInfo.Quotient(
        ConstantVal(KnownNames.quotInd, List(u), canonical.ind.signature.tpe),
        QuotientKind.Induction
      )
    )
  }

  /** A canonical signature: its binders, as locals, and its result type. */
  final private case class Signature(binders: Vector[Local], result: Expr) {
    def tpe: Expr = Expr.pis(binders, result)

    def positionOf(binder: Local): Int = binders.indexOf(binder)
  }

  /**
   * An eliminator of the package: the position of the function it applies (`f` of `Quot.lift`, the
   * minor premise of `Quot.ind`) and of the quotient value it takes apart.
   */
  final private case class Eliminator(signature: Signature, function: Local, value: Local) {
    def functionPosition: Int = signature.positionOf(function)

    def valuePosition: Int = signature.positionOf(value)
  }

  /** The signatures of the package's four constants. */
  final private case class PackageSignatures(quot: Signature, mk: Signature, lift: Eliminator, ind: Eliminator)

  /**
   * The canonical types of the package and of the `Eq` it presupposes, written with named locals of
   * `locals`. Each use of these builds new locals, so a builder belongs to the computation that
   * makes it, together with its supply.
   */
  final private class Signatures(locals: LocalSupply) {
    private val u = Level.Param(KnownNames.quotientUniverse)
    private val v = Level.Param(KnownNames.quotientLiftUniverse)

    private def local(name: Name, tpe: Expr, info: BinderInfo = BinderInfo.Default): Local =
      locals.fresh(name, tpe, info)

    private def carrier(universe: Level): Local =
      local(KnownNames.quotientCarrier, Expr.Sort(universe), BinderInfo.Implicit)

    private def relationOn(alpha: Local, info: BinderInfo): Local = {
      local(KnownNames.quotientRelation, arrow(alpha.toExpr, arrow(alpha.toExpr, Expr.prop)), info)
    }

    private def quotient(alpha: Local, relation: Local): Expr = {
      Expr.applications(Expr.Const(KnownNames.quot, List(u)), List(alpha.toExpr, relation.toExpr))
    }

    private def equality(universe: Level, tpe: Expr, left: Expr, right: Expr): Expr = {
      Expr.applications(Expr.Const(KnownNames.eq, List(universe)), List(tpe, left, right))
    }

    /** The signatures of the four constants of the package. */
    def ofPackage: PackageSignatures = PackageSignatures(quot, mk, lift, ind)

    /** `{α : Sort u} → (α → α → Prop) → Sort u` */
    def quot: Signature = {
      val alpha = carrier(u)
      Signature(Vector(alpha, relationOn(alpha, BinderInfo.Default)), Expr.Sort(u))
    }

    /** `{α : Sort u} → (r : α → α → Prop) → α → Quot r` */
    def mk: Signature = {
      val alpha = carrier(u)
      val relation = relationOn(alpha, BinderInfo.Default)
      Signature(Vector(alpha, relation, local(KnownNames.quotientElement, alpha.toExpr)), quotient(alpha, relation))
    }

    /** `{α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β) → (∀ a b, r a b → f a = f b) → Quot r → β` */
    def lift: Eliminator = {
      val alpha = carrier(u)
      val relation = relationOn(alpha, BinderInfo.Implicit)
      val beta = local(KnownNames.quotientResult, Expr.Sort(v), BinderInfo.Implicit)
      val function = local(KnownNames.quotientFunction, arrow(alpha.toExpr, beta.toExpr))
      val (a, b) =
        (local(KnownNames.quotientElement, alpha.toExpr), local(KnownNames.quotientOtherElement, alpha.toExpr))
      val related = Expr.applications(relation.toExpr, List(a.toExpr, b.toExpr))
      val respected = equality(v, beta.toExpr, Expr.App(function.toExpr, a.toExpr), Expr.App(function.toExpr, b.toExpr))
      val proof = local(KnownNames.quotientProof, Expr.pis(List(a, b), arrow(related, respected)))
      val value = local(KnownNames.quotientValue, quotient(alpha, relation))
      Eliminator(Signature(Vector(alpha, relation, beta, function, proof, value), beta.toExpr), function, value)
    }

    /** `{α : Sort u} → {r : α → α → Prop} → {β : Quot r → Prop} → (∀ a, β (Quot.mk r a)) → ∀ q, β q` */
    def ind: Eliminator = {
      val alpha = carrier(u)
      val relation = relationOn(alpha, BinderInfo.Implicit)
      val motive = local(KnownNames.quotientResult, arrow(quotient(alpha, relation), Expr.prop), BinderInfo.Implicit)
      val a = local(KnownNames.quotientElement, alpha.toExpr)
      val made =
        Expr.applications(Expr.Const(KnownNames.quotMk, List(u)), List(alpha.toExpr, relation.toExpr, a.toExpr))
      val proof = local(KnownNames.quotientProof, Expr.pis(List(a), Expr.App(motive.toExpr, made)))
      val value = local(KnownNames.quotientValue, quotient(alpha, relation))
      Eliminator(
        Signature(Vector(alpha, relation, motive, proof, value), Expr.App(motive.toExpr, value.toExpr)),
        proof,
        value
      )
    }

    /** `Eq.{w} : {α : Sort w} → α → α → Prop` */
    def eq(universe: Name): Expr = {
      val alpha = carrier(Level.Param(universe))
      Expr.pis(List(alpha), arrow(alpha.toExpr, arrow(alpha.toExpr, Expr.prop)))
    }

    /** `Eq.refl.{w} : {α : Sort w} → (a : α) → Eq a a` */
    def refl(universe: Name): Expr = {
      val alpha = carrier(Level.Param(universe))
      val a = local(KnownNames.quotientElement, alpha.toExpr)
      Expr.pis(List(alpha, a), equality(Level.Param(universe), alpha.toExpr, a.toExpr, a.toExpr))
    }
  }

  /** `domain → codomain`, for a codomain that does not depend on the argument. */
  private def arrow(domain: Expr, codomain: Expr): Expr = Expr.Pi(Name.Anonymous, domain, codomain, BinderInfo.Default)

  /** The constants the quotient declaration presupposes: `Eq`, with its constructor. */
  val prerequisites: List[Name] = List(KnownNames.eq)

  /**
   * `Eq` must be an inductive type `Eq.{u} : {α : Sort u} → α → α → Prop` whose one constructor is
   * `Eq.refl.{u} : {α : Sort u} → (a : α) → Eq a a`.
   */
  def checkPrerequisite(environment: Environment): Result[Unit, QuotientError] = {
    val expected = Signatures(LocalSupply())
    environment.inductive(KnownNames.eq) match {
      case None => Result.Err(QuotientError.MissingEq)
      case Some(eq) => {
        (eq.levelParams, eq.constructors) match {
          case (List(universe), List(reflName)) if eq.tpe == expected.eq(universe) => {
            environment.constructor(reflName) match {
              case Some(refl) if refl.levelParams.length == 1 && refl.tpe == expected.refl(refl.levelParams.head) => {
                Result.Ok(())
              }
              case _ => Result.Err(QuotientError.UnexpectedEqRefl)
            }
          }
          case _ => Result.Err(QuotientError.UnexpectedEq)
        }
      }
    }
  }

  private val eliminators: Map[Name, Eliminator] =
    Map(KnownNames.quotLift -> canonical.lift, KnownNames.quotInd -> canonical.ind)

  /** Where the eliminator named `name` takes the function it applies and the quotient value it takes apart. */
  def eliminationOf(name: Name): Option[QuotientElimination] = eliminators.get(name).map { eliminator =>
    QuotientElimination(eliminator.functionPosition, eliminator.valuePosition)
  }

  /** The number of arguments of a fully applied `Quot.mk r a`. */
  val constructorArity: Int = canonical.mk.binders.size

  /** Reduces an eliminator applied to a quotient value that reduces to `Quot.mk r a`. */
  def reduce(term: Expr, whnf: Expr => Expr): Option[Expr] = {
    for {
      head <- term.headConstant
      eliminator <- eliminators.get(head.name)
      arguments = term.arguments
      if arguments.size > eliminator.valuePosition
      element <- constructedElement(whnf(arguments(eliminator.valuePosition)))
    } yield Expr.applications(
      Expr.App(arguments(eliminator.functionPosition), element),
      arguments.drop(eliminator.valuePosition + 1)
    )
  }

  /** The element `a` of a fully applied `Quot.mk r a`. */
  private def constructedElement(term: Expr): Option[Expr] = term match {
    case Expr.App(_, element)
    if term.head.isConstantOf(KnownNames.quotMk) && term.argumentCount == constructorArity => {
      Some(element)
    }
    case _ => None
  }
}
