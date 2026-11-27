package scalean.util

import scala.collection.mutable

/**
 * The values a deterministic function has produced, by argument.
 *
 * A memo table belongs to one computation (a single operation or one checking session) and is
 * discarded with it; nothing outside that computation can observe it. Entries are written once:
 * a key's value is the function's value for that key, whenever it was computed.
 */
final class Memo[K, V] {
  private val entries = mutable.HashMap.empty[K, V]

  /** The remembered value for `key`, computing and remembering it on first use. */
  def apply(key: K)(compute: => V): V = {
    entries.get(key) match {
      case Some(value) => value
      case None => {
        val value = compute
        entries.update(key, value)
        value
      }
    }
  }

  def get(key: K): Option[V] = entries.get(key)

  def contains(key: K): Boolean = entries.contains(key)

  /** Remembers a value established outside `apply`; it must be the function's value for `key`. */
  def remember(key: K, value: V): Unit = entries.update(key, value)
}
