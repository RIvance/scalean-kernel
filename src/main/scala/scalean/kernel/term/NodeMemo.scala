package scalean.kernel.term

import scalean.util.{IdentityKey, Memo, MemoSet}

/**
 * What one traversal of terms computes for each node at each binder depth, each at most once, and
 * which nodes it has visited. Nodes are told apart by identity: equal but distinct nodes may differ
 * in binder names, which a rewrite keeps. A table belongs to the one traversal that makes it.
 */
final class NodeMemo[V] {
  private val values = Memo[(IdentityKey[Expr], Int), V]()
  private val visited = MemoSet[(IdentityKey[Expr], Int)]()

  /** The value for `node` under `depth` binders, computed on the first request. */
  def apply(node: Expr, depth: Int)(compute: => V): V = values((IdentityKey(node), depth))(compute)

  /** Whether this is the first visit of `node` under `depth` binders; from now on, it is visited. */
  def firstVisit(node: Expr, depth: Int): Boolean = {
    val key = (IdentityKey(node), depth)
    if visited.contains(key) then false
    else {
      visited.add(key)
      true
    }
  }
}

/**
 * What one comparison of terms decides for each pair of nodes, at most once. Nodes are told apart
 * by identity, as in `NodeMemo`. A table belongs to the one comparison that makes it.
 */
final class NodePairMemo[V] {
  private val decided = Memo[(IdentityKey[Expr], IdentityKey[Expr], Int), V]()

  /** The verdict on `left` and `right`, which does not depend on the binders around them. */
  def apply(left: Expr, right: Expr)(decide: => V): V = apply(left, right, 0)(decide)

  /** The verdict on `left` and `right` under `depth` binders, decided on the first request. */
  def apply(left: Expr, right: Expr, depth: Int)(decide: => V): V = {
    decided((IdentityKey(left), IdentityKey(right), depth))(decide)
  }
}
