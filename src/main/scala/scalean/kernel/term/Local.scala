package scalean.kernel.term

/** Binder annotations; they never affect checking and are ignored by term equality. */
enum BinderInfo {
  case Default, Implicit, StrictImplicit, InstanceImplicit
}

/** Identity of a local; unique within the admission of one declaration. */
final case class LocalId(value: Long)

/**
 * A local hypothesis: a free variable with its type and, for a `let`, its value. Locals are
 * created when checking goes under a binder; they are equal iff their ids are, and an id is
 * never reused for a different type or value.
 *
 * The type and value are terms, given when the local is made: a local opened on values is given
 * their terms and holds nothing of the values, so that the terms that mention it keep none alive.
 */
final class Local private[term] (
  val id: LocalId,
  val name: Name,
  val tpe: Expr,
  /** The value of a `let`-bound local. */
  val value: Option[Expr],
  val info: BinderInfo
) {

  def toExpr: Expr = Expr.FVar(this)

  /** The type, compiled when a variable of the local is first made from a term that mentions it. */
  lazy val typeProgram: Program = Program.of(tpe)

  /** The value of a `let`-bound local, compiled likewise. */
  lazy val valueProgram: Option[Program] = value.map(Program.of)

  override def equals(other: Any): Boolean = other match {
    case that: Local => id == that.id
    case _ => false
  }

  override def hashCode: Int = id.hashCode

  override def toString: String = s"$name@${id.value}"
}

/**
 * Supplies the ids of fresh locals. A supply belongs to the admission of one declaration; locals
 * never outlive it, because every admitted constant is a closed term.
 */
final class LocalSupply {
  private var issued: Long = 0

  def fresh(name: Name, tpe: Expr, info: BinderInfo): Local = Local(nextId(), name, tpe, None, info)

  def freshLet(name: Name, tpe: Expr, value: Expr): Local = {
    Local(nextId(), name, tpe, Some(value), BinderInfo.Default)
  }

  private def nextId(): LocalId = {
    issued += 1
    LocalId(issued)
  }
}
