package scalean.kernel.term

import scala.annotation.tailrec

import scalean.util.{Memo, MemoSet}

/** Substitution, abstraction and the traversals they are built from. */
private[term] object Binding {

  /** A node of one input DAG at a binder depth: what one step of a traversal visits. */
  private type NodeAtDepth = (Identity, Int)

  private def nodeAt(node: Expr, depth: Int): NodeAtDepth = (Identity(node), depth)

  /**
   * Rewrites `term` top-down. `rule(subterm, depth)` decides a subterm outright or returns `None`
   * to descend into it. The result of descending into a node is remembered for this call, so a
   * shared node is rewritten once per binder depth; a node whose children are unchanged is kept,
   * so the result shares as much as the input.
   */
  def rewrite(term: Expr)(rule: (Expr, Int) => Option[Expr]): Expr = {
    val rewritten = Memo[NodeAtDepth, Expr]()

    def visit(subterm: Expr, depth: Int): Expr = {
      rule(subterm, depth).getOrElse(rewritten(nodeAt(subterm, depth))(descend(subterm, depth)))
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
      test(subterm, depth).getOrElse(examined(nodeAt(subterm, depth)) {
        subterm.childrenUnderBinders.exists((child, binders) => visit(child, depth + binders))
      })
    }

    visit(term, 0)
  }

  /** The names `terms` mention (`Expr.references`); each node once, with an explicit stack of pending nodes. */
  def references(terms: Iterable[Expr]): Set[Name] = {
    @tailrec
    def visit(pending: List[Expr], visited: Set[Identity], found: Set[Name]): Set[Name] = pending match {
      case Nil => found
      case node :: rest if visited.contains(Identity(node)) => visit(rest, visited, found)
      case node :: rest => visit(node.children ++ rest, visited + Identity(node), found ++ mentioned(node))
    }
    visit(terms.toList, Set.empty, Set.empty)
  }

  private def mentioned(node: Expr): List[Name] = node match {
    case Expr.Const(name, _) => List(name)
    case Expr.Projection(structureName, _, _) => List(structureName)
    case Expr.Lit(literal) => literal.constants
    case _ => Nil
  }

  /**
   * The findings of a top-down search: `select(subterm, depth)` finds a value at a subterm, skips
   * it, or descends into its children. Each node is searched once per binder depth, at its first
   * visit, so findings come in the order of first occurrence and their number is bounded by the
   * nodes of the DAG, not by its paths.
   */
  def collect[A](term: Expr)(select: (Expr, Int) => Search[A]): Vector[A] = {
    val searched = MemoSet[NodeAtDepth]()

    def visit(subterm: Expr, depth: Int, found: Vector[A]): Vector[A] = {
      val node = nodeAt(subterm, depth)
      if searched.contains(node) then {
        found
      } else {
        searched.add(node)
        select(subterm, depth) match {
          case Search.Found(value) => found :+ value
          case Search.Skip => found
          case Search.Descend => {
            subterm.childrenUnderBinders.foldLeft(found) { case (accumulated, (child, binders)) =>
              visit(child, depth + binders, accumulated)
            }
          }
        }
      }
    }

    visit(term, 0, Vector.empty)
  }

  /**
   * Rewrites the loose bound variables at or above `start`, counted outside the binders crossed:
   * `replace(index, depth)` is the term for `#index` met under `depth` binders. Subterms without
   * such variables are kept.
   */
  private def mapLooseBVars(term: Expr, start: Int)(replace: (Int, Int) => Expr): Expr = {
    rewrite(term) { (subterm, depth) =>
      if subterm.looseBVarRange <= start + depth then {
        Some(subterm)
      } else {
        subterm match {
          case Expr.BVar(index) => Some(replace(index, depth))
          case _ => None
        }
      }
    }
  }

  /** A substituted value lands under `depth` binders, so its own loose variables shift by `depth`. */
  def instantiate(term: Expr, values: IndexedSeq[Expr], reversed: Boolean): Expr = {
    if values.isEmpty then {
      term
    } else {
      mapLooseBVars(term, 0) { (index, depth) =>
        val position = index - depth
        if position < values.size then
          shift(values(if reversed then values.size - 1 - position else position), 0, depth)
        else Expr.BVar(index - values.size)
      }
    }
  }

  /** Adds `amount`, which may be negative, to the loose bound variables at or above `start`. */
  def shift(term: Expr, start: Int, amount: Int): Expr = {
    if amount == 0 then term else mapLooseBVars(term, start)((index, _) => Expr.BVar(index + amount))
  }

  def abstractOver(term: Expr, locals: Seq[Local]): Expr = {
    val positions = locals.zipWithIndex.toMap
    rewrite(term) { (subterm, depth) =>
      if !subterm.hasFreeVariables then {
        Some(subterm)
      } else {
        subterm match {
          case Expr.FVar(local) => {
            Some(positions.get(local).fold(subterm)(index => Expr.BVar(depth + locals.size - 1 - index)))
          }
          case _ => None
        }
      }
    }
  }

  def instantiateLevelParams(term: Expr, substitution: LevelSubstitution): Expr = {
    if substitution.isEmpty then {
      term
    } else {
      rewrite(term) { (subterm, _) =>
        if !subterm.hasLevelParams then {
          Some(subterm)
        } else {
          subterm match {
            case Expr.Sort(level) => Some(Expr.Sort(level.instantiate(substitution)))
            case Expr.Const(name, levels) => Some(Expr.Const(name, levels.map(_.instantiate(substitution))))
            case _ => None
          }
        }
      }
    }
  }

  def hasLooseBVar(term: Expr, index: Int): Boolean = {
    exists(term) { (subterm, depth) =>
      if subterm.looseBVarRange <= index + depth then {
        Some(false)
      } else {
        subterm match {
          case Expr.BVar(found) => Some(found == index + depth)
          case _ => None
        }
      }
    }
  }

  def existsSubterm(term: Expr, predicate: (Expr, Int) => Boolean): Boolean = {
    exists(term)((subterm, depth) => if predicate(subterm, depth) then Some(true) else None)
  }
}
