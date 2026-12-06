package scalean.kernel.semantic

/**
 * A value as a key for the term it stands for: equal to the key of any value that stands for the
 * same term (`Value.same`), however the two were built. Its hash is the term's structural hash.
 */
final private[semantic] class TermKey(val value: Value) {
  override def equals(other: Any): Boolean = other match {
    case that: TermKey => value.same(that.value)
    case _ => false
  }

  override def hashCode: Int = java.lang.Long.hashCode(value.hash)
}
