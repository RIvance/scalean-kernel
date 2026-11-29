package scalean.kernel

import scalean.kernel.environment.{
  ConstantInfo,
  ConstantVal,
  ConstructorType,
  Declaration,
  DefinitionSafety,
  InductiveType,
  ReducibilityHints
}
import scalean.kernel.term.{BinderInfo, Expr, Level, Literal, Local, LocalSupply, Name, Natural}

/**
 * Concise construction of terms and declarations for tests. Binders take a Scala function of the
 * bound variable, which is a fresh local closed off by the kernel's own abstraction.
 */
object TermSyntax {
  private val locals = LocalSupply()

  def name(dotted: String): Name = Name.of(dotted.split('.').toSeq*)

  def param(parameter: String): Level = Level.Param(name(parameter))

  def const(dotted: String, levels: Level*): Expr = Expr.Const(name(dotted), levels.toList)

  def sort(level: Level): Expr = Expr.Sort(level)

  val prop: Expr = Expr.prop
  val type0: Expr = Expr.Sort(Level.Zero.succ)

  def natural(value: BigInt): Expr = Expr.Lit(Literal.NatValue(Natural.from(value).get))

  def string(value: String): Expr = Expr.Lit(Literal.StringValue(value))

  extension (function: Expr) {
    def apply(arguments: Expr*): Expr = Expr.applications(function, arguments)
  }

  def pi(binder: String, domain: Expr, info: BinderInfo = BinderInfo.Default)(body: Expr => Expr): Expr = {
    val local = locals.fresh(name(binder), domain, info)
    Expr.pis(List(local), body(local.toExpr))
  }

  def implicitPi(binder: String, domain: Expr)(body: Expr => Expr): Expr = pi(binder, domain, BinderInfo.Implicit)(body)

  def lambda(binder: String, domain: Expr)(body: Expr => Expr): Expr = {
    val local = locals.fresh(name(binder), domain, BinderInfo.Default)
    Expr.lambdas(List(local), body(local.toExpr))
  }

  def let(binder: String, tpe: Expr, value: Expr)(body: Expr => Expr): Expr = {
    val local = locals.freshLet(name(binder), tpe, value)
    Expr.lambdas(List(local), body(local.toExpr))
  }

  def arrow(domain: Expr, codomain: Expr): Expr = pi("a", domain)(_ => codomain)

  /** The Π binders of a type as fresh locals, each typed over the ones before it. */
  def telescope(tpe: Expr): Vector[Local] = tpe match {
    case Expr.Pi(binder, domain, body, info) => {
      val local = locals.fresh(binder, domain, info)
      local +: telescope(body.instantiateOne(local.toExpr))
    }
    case _ => Vector.empty
  }

  def axiom(dotted: String, tpe: Expr, levelParams: String*): Declaration = {
    Declaration.AxiomDeclaration(ConstantInfo.Axiom(
      ConstantVal(name(dotted), levelParams.map(name).toList, tpe),
      false
    ))
  }

  def definition(dotted: String, tpe: Expr, value: Expr, levelParams: String*): Declaration = {
    val constant = ConstantVal(name(dotted), levelParams.map(name).toList, tpe)
    Declaration.DefinitionDeclaration(
      ConstantInfo.Definition(constant, value, ReducibilityHints.Regular(1), DefinitionSafety.Safe, List(name(dotted)))
    )
  }

  def theorem(dotted: String, tpe: Expr, value: Expr, levelParams: String*): Declaration = {
    val constant = ConstantVal(name(dotted), levelParams.map(name).toList, tpe)
    Declaration.TheoremDeclaration(ConstantInfo.Theorem(constant, value, List(name(dotted))))
  }

  def opaque(dotted: String, tpe: Expr, value: Expr, levelParams: String*): Declaration = {
    val constant = ConstantVal(name(dotted), levelParams.map(name).toList, tpe)
    Declaration.OpaqueDeclaration(ConstantInfo.Opaque(constant, value, isUnsafe = false, List(name(dotted))))
  }

  def inductiveType(dotted: String, tpe: Expr, constructors: (String, Expr)*): InductiveType = {
    InductiveType(
      name(dotted),
      tpe,
      constructors.map((constructor, tpe) => ConstructorType(name(constructor), tpe)).toList
    )
  }

  def inductive(levelParams: List[String], parameterCount: Int, types: InductiveType*): Declaration = {
    Declaration.InductiveDeclaration(levelParams.map(name), parameterCount, types.toList, isUnsafe = false)
  }
}
