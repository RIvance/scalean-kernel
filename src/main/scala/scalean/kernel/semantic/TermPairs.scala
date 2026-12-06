package scalean.kernel.semantic

import scala.util.hashing.MurmurHash3

import scalean.util.MemoSet

/**
 * A set of unordered pairs of terms, given as values that stand for them. A pair added for two
 * values is found again for any two values that stand for the same terms (`Value.same`: the same
 * objects, or else equal hashes and equal nodes), however they were built and in either order. A
 * set belongs to the session that keeps it.
 */
final class TermPairs {
  private val members = MemoSet[TermPairs.Pair]()

  def contains(left: Value, right: Value): Boolean = members.contains(TermPairs.Pair(left, right))

  def add(left: Value, right: Value): Unit = members.add(TermPairs.Pair(left, right))
}

object TermPairs {

  /**
   * Two values as an unordered pair of the terms they stand for: equal to a pair of values that
   * stand for the same terms, in either order. Its hash, from the values' hashes, is
   * symmetric and, unlike a combination such as `xor`, not constant on pairs of equal terms.
   */
  final private class Pair(val first: Value, val second: Value) {
    override def equals(other: Any): Boolean = other match {
      case that: Pair => {
        (same(first, that.first) && same(second, that.second)) || (same(first, that.second) && same(second, that.first))
      }
      case _ => false
    }

    override def hashCode: Int = MurmurHash3.unorderedHash(List(hashOf(first), hashOf(second)), MurmurHash3.setSeed)

    private def same(left: Value, right: Value): Boolean = left.same(right)

    private def hashOf(value: Value): Int = java.lang.Long.hashCode(value.hash)
  }
}
