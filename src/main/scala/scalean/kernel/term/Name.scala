package scalean.kernel.term

import scala.util.hashing.MurmurHash3

/**
 * Hierarchical Lean names: string and numeric segments appended to a prefix.
 *
 * A name is a key of the environment and of every table by constant, so it computes its hash once,
 * when it is made, from its prefix's and its last segment's, as the reference's names do: hashing a
 * name costs one step rather than one per segment.
 */
enum Name {
  case Anonymous
  case Str(prefix: Name, segment: String)
  case Num(prefix: Name, segment: Natural)

  private val hash: Int = MurmurHash3.caseClassHash(this)

  override def hashCode: Int = hash

  def str(segment: String): Name = Name.Str(this, segment)
  def num(segment: Natural): Name = Name.Num(this, segment)

  /** True iff `this` is `other` or one of its prefixes. */
  def isPrefixOf(other: Name): Boolean = {
    this == other ||
    (other match {
      case Name.Str(prefix, _) => isPrefixOf(prefix)
      case Name.Num(prefix, _) => isPrefixOf(prefix)
      case Name.Anonymous => false
    })
  }

  /** Replaces the prefix `from` by `to`; a name without that prefix is returned unchanged. */
  def replacePrefix(from: Name, to: Name): Name = {
    if this == from then {
      to
    } else {
      this match {
        case Name.Str(prefix, segment) => Name.Str(prefix.replacePrefix(from, to), segment)
        case Name.Num(prefix, segment) => Name.Num(prefix.replacePrefix(from, to), segment)
        case Name.Anonymous => this
      }
    }
  }

  /** Lean's `append_after(suffix)`: the suffix appended to the last string segment. */
  def withSuffix(suffix: String): Name = this match {
    case Name.Str(prefix, segment) => Name.Str(prefix, segment + suffix)
    case _ => Name.Str(this, suffix)
  }

  /** Lean's `append_after(i)`: `_i` appended to the last string segment (`u` becomes `u_1`). */
  def withIndexSuffix(index: Int): Name = withSuffix(s"_$index")

  /** The name whose segments are those of `this` followed by those of `suffix`. */
  def append(suffix: Name): Name = suffix match {
    case Name.Anonymous => this
    case Name.Str(prefix, segment) => Name.Str(append(prefix), segment)
    case Name.Num(prefix, segment) => Name.Num(append(prefix), segment)
  }

  def segments: List[String] = this match {
    case Name.Anonymous => Nil
    case Name.Str(prefix, segment) => prefix.segments :+ segment
    case Name.Num(prefix, segment) => prefix.segments :+ segment.show
  }

  override def toString: String = if this == Name.Anonymous then "[anonymous]" else segments.mkString(".")
}

object Name {

  /** The name with the given string segments, outermost first: `Name.of("Nat", "add")`. */
  def of(segments: String*): Name = segments.foldLeft(Anonymous: Name)(_.str(_))
}
