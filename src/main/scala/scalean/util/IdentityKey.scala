package scalean.util

/**
 * An object as a memo key, compared by identity: two keys are equal iff they hold the same object.
 * A memo keyed by identity is valid when the memoized function depends only on immutable objects,
 * whose identity determines them; equal but distinct objects only miss a remembered result.
 */
final class IdentityKey[+A <: AnyRef](val value: A) {
  override def equals(other: Any): Boolean = other match {
    case that: IdentityKey[?] => value eq that.value
    case _ => false
  }

  override def hashCode: Int = System.identityHashCode(value)
}
