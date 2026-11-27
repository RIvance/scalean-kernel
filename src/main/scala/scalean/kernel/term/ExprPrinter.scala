package scalean.kernel.term

/**
 * Renders terms as text for diagnostics. A term's tree can be exponentially larger than the term,
 * so rendering produces its text lazily and stops at a length bound.
 */
object ExprPrinter {

  /** The number of characters of a term that diagnostics show. */
  val diagnosticLength: Int = 2000

  private val ellipsis = "…"

  def render(term: Expr, maximumLength: Int): String = {
    val pieces = text(term)
    val lengths = pieces.scanLeft(0)(_ + _.length).tail
    val shown = pieces.lazyZip(lengths).takeWhile((_, length) => length <= maximumLength).map(_._1).toList
    if pieces.lengthCompare(shown.length) > 0 then shown.mkString + ellipsis else shown.mkString
  }

  private def text(term: Expr): LazyList[String] = term match {
    case Expr.BVar(index) => LazyList(s"#$index")
    case Expr.FVar(local) => LazyList(s"${local.name}@${local.id.value}")
    case Expr.Sort(level) => LazyList(s"Sort ($level)")
    case Expr.Const(name, Nil) => LazyList(name.toString)
    case Expr.Const(name, levels) => LazyList(s"$name.{${levels.mkString(", ")}}")
    case Expr.Lit(literal) => LazyList(literal.toString)
    case application: Expr.App => {
      "(" #:: text(application.head) #:::
      application.arguments.to(LazyList).flatMap(argument => " " #:: text(argument)) #::: LazyList(")")
    }
    case Expr.Lambda(name, domain, body, _) => binder(s"fun ($name : ", domain, ") => ", body)
    case Expr.Pi(name, domain, body, _) => binder(s"(($name : ", domain, ") → ", body)
    case Expr.Let(name, tpe, value, body) => {
      s"(let $name : " #:: text(tpe) #::: " := " #:: text(value) #::: "; " #:: text(body) #::: LazyList(")")
    }
    case Expr.Projection(structureName, fieldIndex, struct) => text(struct) #:::
      LazyList(s".$structureName.$fieldIndex")
  }

  private def binder(opening: String, domain: Expr, separator: String, body: Expr): LazyList[String] = {
    opening #:: text(domain) #::: separator #:: text(body) #::: LazyList(")")
  }
}
