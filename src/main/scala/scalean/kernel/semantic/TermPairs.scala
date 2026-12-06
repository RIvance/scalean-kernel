package scalean.kernel.semantic

import scala.util.hashing.MurmurHash3

import scalean.util.MemoSet

/**
 * A set of unordered pairs of terms, given as thunks that stand for them. A pair added for two
 * thunks is found again for any two thunks that stand for the same terms (`Thunk.same`: the same
 * objects, or else equal hashes and equal nodes), however they were built and in either order. A
 * set belongs to the session that keeps it.
 */
final class TermPairs {
  private val members = MemoSet[TermPairs.Pair]()

  def contains(left: Thunk, right: Thunk): Boolean = members.contains(TermPairs.Pair(left, right))

  def add(left: Thunk, right: Thunk): Unit = members.add(TermPairs.Pair(left, right))
}

object TermPairs {

  /**
   * Two thunks as an unordered pair of the terms they stand for: equal to a pair of thunks that
   * stand for the same terms, in either order. Its hash, from the thunks' hashes, is symmetric and,
   * unlike a combination such as `xor`, not constant on pairs of equal terms.
   */
  final private class Pair(val first: Thunk, val second: Thunk) {
    override def equals(other: Any): Boolean = other match {
      case that: Pair => {
        (first.same(that.first) && second.same(that.second)) || (first.same(that.second) && second.same(that.first))
      }
      case _ => false
    }

    override def hashCode: Int = {
      MurmurHash3.unorderedHash(List(first.hash, second.hash).map(java.lang.Long.hashCode), MurmurHash3.setSeed)
    }
  }
}
