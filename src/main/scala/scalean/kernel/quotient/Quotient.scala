package scalean.kernel.quotient

import scalean.kernel.contract.QuotientError
import scalean.kernel.environment.{ConstantInfo, ConstantVal, Environment, QuotientKind}
import scalean.kernel.term.{BinderInfo, Expr, KnownNames, Level, Local, LocalSupply, Name}

/**
 * The quotient package: its four constants, the `Eq` they presuppose, and their reduction rules
 *
 * {{{
 * Quot.lift f h (Quot.mk r a) x⃗ ⇝ f a x⃗        Quot.ind h (Quot.mk r a) x⃗ ⇝ h a x⃗
 * }}}
 */
object Quotient {

  /** The constants of the quotient declaration, in the reference kernel's order. */
  val constants: List[ConstantInfo.Quotient] = {
    val signatures = Signatures(LocalSupply())
    List(
      ConstantInfo.Quotient(ConstantVal(KnownNames.quot, List(signatures.u), signatures.quotType), QuotientKind.Type),
      ConstantInfo.Quotient(
        ConstantVal(KnownNames.quotMk, List(signatures.u), signatures.mkType),
        QuotientKind.Constructor
      ),
      ConstantInfo.Quotient(
        ConstantVal(KnownNames.quotLift, List(signatures.u, signatures.v), signatures.liftType),
        QuotientKind.Lift
      ),
      ConstantInfo.Quotient(
        ConstantVal(KnownNames.quotInd, List(signatures.u), signatures.indType),
        QuotientKind.Induction
      )
    )
  }

  /** The canonical types, written with named locals. */
  final private class Signatures(locals: LocalSupply) {
    val u: Name = KnownNames.quotientUniverse
    val v: Name = KnownNames.quotientLiftUniverse
    private val sortU = Expr.Sort(Level.Param(u))
    private val sortV = Expr.Sort(Level.Param(v))

    private def local(name: String, tpe: Expr, info: BinderInfo = BinderInfo.Default): Local = {
      locals.fresh(Name.of(name), tpe, info)
    }

    private def quot(alpha: Local, relation: Local): Expr = {
      Expr.applications(Expr.Const(KnownNames.quot, List(Level.Param(u))), List(alpha.toExpr, relation.toExpr))
    }

    private def relationOn(alpha: Local, info: BinderInfo): Local =
      local("r", arrow(alpha.toExpr, arrow(alpha.toExpr, Expr.prop)), info)

    /** `{α : Sort u} → (α → α → Prop) → Sort u` */
    val quotType: Expr = {
      val alpha = local("α", sortU, BinderInfo.Implicit)
      Expr.pis(List(alpha, relationOn(alpha, BinderInfo.Default)), sortU)
    }

    /** `{α : Sort u} → (r : α → α → Prop) → α → Quot r` */
    val mkType: Expr = {
      val alpha = local("α", sortU, BinderInfo.Implicit)
      val relation = relationOn(alpha, BinderInfo.Default)
      Expr.pis(List(alpha, relation, local("a", alpha.toExpr)), quot(alpha, relation))
    }

    /** `{α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β) → (∀ a b, r a b → f a = f b) → Quot r → β` */
    val liftType: Expr = {
      val alpha = local("α", sortU, BinderInfo.Implicit)
      val relation = relationOn(alpha, BinderInfo.Implicit)
      val beta = local("β", sortV, BinderInfo.Implicit)
      val function = local("f", arrow(alpha.toExpr, beta.toExpr))
      val (a, b) = (local("a", alpha.toExpr), local("b", alpha.toExpr))
      val respects = Expr.pis(
        List(a, b),
        arrow(
          Expr.applications(relation.toExpr, List(a.toExpr, b.toExpr)),
          Expr.applications(
            Expr.Const(KnownNames.eq, List(Level.Param(v))),
            List(beta.toExpr, Expr.App(function.toExpr, a.toExpr), Expr.App(function.toExpr, b.toExpr))
          )
        )
      )
      Expr.pis(List(alpha, relation, beta, function), arrow(respects, arrow(quot(alpha, relation), beta.toExpr)))
    }

    /** `{α : Sort u} → {r : α → α → Prop} → {β : Quot r → Prop} → (∀ a, β (Quot.mk r a)) → ∀ q, β q` */
    val indType: Expr = {
      val alpha = local("α", sortU, BinderInfo.Implicit)
      val relation = relationOn(alpha, BinderInfo.Implicit)
      val motive = local("β", arrow(quot(alpha, relation), Expr.prop), BinderInfo.Implicit)
      val a = local("a", alpha.toExpr)
      val mk = Expr.applications(
        Expr.Const(KnownNames.quotMk, List(Level.Param(u))),
        List(alpha.toExpr, relation.toExpr, a.toExpr)
      )
      val q = local("q", quot(alpha, relation))
      Expr.pis(
        List(alpha, relation, motive),
        arrow(Expr.pis(List(a), Expr.App(motive.toExpr, mk)), Expr.pis(List(q), Expr.App(motive.toExpr, q.toExpr)))
      )
    }
  }

  /** `domain → codomain`, for a codomain that does not depend on the argument. */
  private def arrow(domain: Expr, codomain: Expr): Expr = Expr.Pi(Name.Anonymous, domain, codomain, BinderInfo.Default)

  /**
   * `Eq` must be an inductive type `Eq.{u} : {α : Sort u} → α → α → Prop` whose one constructor is
   * `Eq.refl.{u} : {α : Sort u} → (a : α) → Eq a a`.
   */
  def checkPrerequisite(environment: Environment): Option[QuotientError] = {
    environment.inductive(KnownNames.eq) match {
      case None => Some(QuotientError.MissingEq)
      case Some(eq) => {
        (eq.levelParams, eq.constructors) match {
          case (List(parameter), List(reflName)) if eq.tpe == expectedEqType(parameter) => {
            environment.constructor(reflName) match {
              case Some(refl) if refl.levelParams.length == 1 && refl.tpe == expectedReflType(refl.levelParams.head) =>
                None
              case _ => Some(QuotientError.UnexpectedEqRefl)
            }
          }
          case _ => Some(QuotientError.UnexpectedEq)
        }
      }
    }
  }

  private def expectedEqType(parameter: Name): Expr = {
    val locals = LocalSupply()
    val alpha = locals.fresh(Name.of("α"), Expr.Sort(Level.Param(parameter)), BinderInfo.Implicit)
    Expr.pis(List(alpha), arrow(alpha.toExpr, arrow(alpha.toExpr, Expr.prop)))
  }

  private def expectedReflType(parameter: Name): Expr = {
    val locals = LocalSupply()
    val alpha = locals.fresh(Name.of("α"), Expr.Sort(Level.Param(parameter)), BinderInfo.Implicit)
    val a = locals.fresh(Name.of("a"), alpha.toExpr, BinderInfo.Default)
    Expr.pis(
      List(alpha, a),
      Expr.applications(Expr.Const(KnownNames.eq, List(Level.Param(parameter))), List(alpha.toExpr, a.toExpr, a.toExpr))
    )
  }

  /** The binders of a canonical signature, outermost first. */
  private def binders(tpe: Expr): List[BinderInfo] = tpe match {
    case Expr.Pi(_, _, body, info) => info :: binders(body)
    case _ => Nil
  }

  /**
   * An eliminator of the package and where its arguments are: its function (`f` of `Quot.lift`,
   * the minor premise of `Quot.ind`) is the first explicit argument, the quotient value the last.
   */
  final private case class Eliminator(functionPosition: Int, majorPosition: Int)

  private val eliminators: Map[Name, Eliminator] = constants.collect {
    case constant if constant.kind == QuotientKind.Lift || constant.kind == QuotientKind.Induction => {
      val arguments = binders(constant.tpe)
      constant.name -> Eliminator(arguments.indexOf(BinderInfo.Default), arguments.length - 1)
    }
  }.toMap

  /** `Quot.mk` is fully applied when it has all the arguments of its signature. */
  private val constructorArity: Int = constants.collectFirst {
    case constant if constant.kind == QuotientKind.Constructor => binders(constant.tpe).length
  }.get

  /** Reduces an eliminator applied to a quotient value that reduces to `Quot.mk r a`. */
  def reduce(term: Expr, whnf: Expr => Expr): Option[Expr] = {
    for {
      head <- term.headConstant
      eliminator <- eliminators.get(head.name)
      arguments = term.arguments
      if arguments.size > eliminator.majorPosition
      value <- constructedValue(whnf(arguments(eliminator.majorPosition)))
    } yield Expr.applications(
      Expr.App(arguments(eliminator.functionPosition), value),
      arguments.drop(eliminator.majorPosition + 1)
    )
  }

  /** The value `a` of `Quot.mk r a`. */
  private def constructedValue(term: Expr): Option[Expr] = term match {
    case Expr.App(_, value) if term.head.isConstantOf(KnownNames.quotMk) && term.argumentCount == constructorArity =>
      Some(value)
    case _ => None
  }
}
