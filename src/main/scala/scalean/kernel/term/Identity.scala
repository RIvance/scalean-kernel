package scalean.kernel.term

/**
 * A term compared by identity. Within one traversal or comparison, the nodes of the input DAGs
 * are told apart by identity: distinct but equal nodes may differ in binder names, which a
 * rewrite preserves.
 */
final private[term] class Identity(val node: Expr) {
  override def equals(other: Any): Boolean = other match {
    case that: Identity => node eq that.node
    case _ => false
  }

  override def hashCode: Int = System.identityHashCode(node)
}
