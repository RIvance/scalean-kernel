package scalean.kernel.term

import scalean.util.Memo

/**
 * A node of one input DAG at a binder depth. Within one traversal, a node is identified by its
 * identity: distinct but equal nodes may differ in binder names, which a rewrite preserves.
 */
final private class NodeAtDepth(val node: Expr, val depth: Int) {
  override def equals(other: Any): Boolean = other match {
    case that: NodeAtDepth => (node eq that.node) && depth == that.depth
    case _ => false
  }

  override def hashCode: Int = 31 * System.identityHashCode(node) + depth
}

/** Substitution, abstraction and the traversals they are built from. */
private[term] object Binding {

  /**
   * Rewrites `term` top-down. `rule(subterm, depth)` decides a subterm outright or returns `None`
   * to descend into it. The result of descending into a node is remembered for this call, so a
   * shared node is rewritten once per binder depth; a node whose children are unchanged is kept,
   * so the result shares as much as the input.
   */
  def rewrite(term: Expr)(rule: (Expr, Int) => Option[Expr]): Expr = {
    val rewritten = Memo[NodeAtDepth, Expr]()

    def visit(subterm: Expr, depth: Int): Expr = {
      rule(subterm, depth).getOrElse(rewritten(NodeAtDepth(subterm, depth))(descend(subterm, depth)))
    }

    def descend(subterm: Expr, depth: Int): Expr = subterm match {
      case Expr.App(function, argument) => {
        val (newFunction, newArgument) = (visit(function, depth), visit(argument, depth))
        if (newFunction eq function) && (newArgument eq argument) then subterm else Expr.App(newFunction, newArgument)
      }
      case Expr.Lambda(name, domain, body, info) => {
        val (newDomain, newBody) = (visit(domain, depth), visit(body, depth + 1))
        if (newDomain eq domain) && (newBody eq body) then subterm else Expr.Lambda(name, newDomain, newBody, info)
      }
      case Expr.Pi(name, domain, body, info) => {
        val (newDomain, newBody) = (visit(domain, depth), visit(body, depth + 1))
        if (newDomain eq domain) && (newBody eq body) then subterm else Expr.Pi(name, newDomain, newBody, info)
      }
      case Expr.Let(name, tpe, value, body) => {
        val (newType, newValue, newBody) = (visit(tpe, depth), visit(value, depth), visit(body, depth + 1))
        if (newType eq tpe) && (newValue eq value) && (newBody eq body) then subterm
        else Expr.Let(name, newType, newValue, newBody)
      }
      case Expr.Projection(structureName, fieldIndex, struct) => {
        val newStruct = visit(struct, depth)
        if newStruct eq struct then subterm else Expr.Projection(structureName, fieldIndex, newStruct)
      }
      case Expr.BVar(_) | Expr.FVar(_) | Expr.Sort(_) | Expr.Const(_, _) | Expr.Lit(_) => subterm
    }

    visit(term, 0)
  }

  /**
   * Whether some subterm satisfies a test that decides a subterm outright or returns `None` to
   * look into its children. Each shared node is examined once per binder depth.
   */
  def exists(term: Expr)(test: (Expr, Int) => Option[Boolean]): Boolean = {
    val examined = Memo[NodeAtDepth, Boolean]()

    def visit(subterm: Expr, depth: Int): Boolean = {
      test(subterm, depth).getOrElse(examined(NodeAtDepth(subterm, depth)) {
        subterm match {
          case Expr.Lambda(_, domain, body, _) => visit(domain, depth) || visit(body, depth + 1)
          case Expr.Pi(_, domain, body, _) => visit(domain, depth) || visit(body, depth + 1)
          case Expr.Let(_, tpe, value, body) => visit(tpe, depth) || visit(value, depth) || visit(body, depth + 1)
          case _ => subterm.children.exists(visit(_, depth))
        }
      })
    }

    visit(term, 0)
  }

  /**
   * The findings of a top-down search: `select(subterm, depth)` finds a value at a subterm, skips
   * it, or descends into its children. Each node is searched once per binder depth, at its first
   * visit, so findings come in the order of first occurrence and their number is bounded by the
   * nodes of the DAG, not by its paths.
   */
  def collect[A](term: Expr)(select: (Expr, Int) => Search[A]): Vector[A] = {
    val searched = Memo[NodeAtDepth, Unit]()

    def visit(subterm: Expr, depth: Int, found: Vector[A]): Vector[A] = {
      val node = NodeAtDepth(subterm, depth)
      if searched.contains(node) then {
        found
      } else {
        searched.remember(node, ())
        select(subterm, depth) match {
          case Search.Found(value) => found :+ value
          case Search.Skip => found
          case Search.Descend => {
            subterm.childrenUnderBinders.foldLeft(found) { (accumulated, child) =>
              visit(child._1, depth + child._2, accumulated)
            }
          }
        }
      }
    }

    visit(term, 0, Vector.empty)
  }

  /** A substituted value lands under `depth` binders, so its own loose variables shift by `depth`. */
  def instantiate(term: Expr, values: IndexedSeq[Expr], reversed: Boolean): Expr = {
    if values.isEmpty then term
    else
      rewrite(term) { (subterm, depth) =>
        if subterm.looseBVarRange <= depth then Some(subterm)
        else
          subterm match {
            case Expr.BVar(index) => {
              val position = index - depth
              if position < values.size then {
                Some(lift(if reversed then values(values.size - 1 - position) else values(position), 0, depth))
              } else {
                Some(Expr.BVar(index - values.size))
              }
            }
            case _ => None
          }
      }
  }

  def lift(term: Expr, start: Int, amount: Int): Expr = {
    if amount == 0 then term
    else
      rewrite(term) { (subterm, depth) =>
        if subterm.looseBVarRange <= start + depth then Some(subterm)
        else
          subterm match {
            case Expr.BVar(index) => Some(Expr.BVar(index + amount))
            case _ => None
          }
      }
  }

  def lower(term: Expr, start: Int, amount: Int): Expr = {
    if amount == 0 then term
    else
      rewrite(term) { (subterm, depth) =>
        if subterm.looseBVarRange <= start + depth then Some(subterm)
        else
          subterm match {
            case Expr.BVar(index) => Some(Expr.BVar(index - amount))
            case _ => None
          }
      }
  }

  def abstractOver(term: Expr, locals: Seq[Local]): Expr = {
    val positions = locals.zipWithIndex.toMap
    rewrite(term) { (subterm, depth) =>
      if !subterm.hasFreeVariables then Some(subterm)
      else
        subterm match {
          case Expr.FVar(local) =>
            Some(positions.get(local).fold(subterm)(index => Expr.BVar(depth + locals.size - 1 - index)))
          case _ => None
        }
    }
  }

  def instantiateLevelParams(term: Expr, substitution: LevelSubstitution): Expr = {
    if substitution.isEmpty then term
    else
      rewrite(term) { (subterm, _) =>
        if !subterm.hasLevelParams then Some(subterm)
        else
          subterm match {
            case Expr.Sort(level) => Some(Expr.Sort(level.instantiate(substitution)))
            case Expr.Const(name, levels) => Some(Expr.Const(name, levels.map(_.instantiate(substitution))))
            case _ => None
          }
      }
  }

  def hasLooseBVar(term: Expr, index: Int): Boolean = {
    exists(term) { (subterm, depth) =>
      if subterm.looseBVarRange <= index + depth then Some(false)
      else
        subterm match {
          case Expr.BVar(found) => Some(found == index + depth)
          case _ => None
        }
    }
  }

  def existsSubterm(term: Expr, predicate: (Expr, Int) => Boolean): Boolean = {
    exists(term)((subterm, depth) => if predicate(subterm, depth) then Some(true) else None)
  }
}
