package scalean.kernel.semantic

import scala.util.hashing.MurmurHash3

import scalean.kernel.term.{Expr, LevelSubstitution, LooseRenaming}

/**
 * A term in an environment, as a memo key for what a session computes from it: the term, the
 * instantiation of universe parameters if the term has any, and the entries of the loose bound
 * variables that occur in it, in the order of their indices. Two occurrences are equal when their
 * entries are the same (by the identity of their thunks), their levels are, and their terms are
 * alpha-equivalent up to the numbering of their loose bound variables (`LooseRenaming`): then they
 * stand for the same term. A computation that reads only the term and these, such as evaluation or
 * inference, can so be shared between occurrences of one term in different environments, under
 * other binders and at other de Bruijn indices, as the reference shares it between equal terms.
 * The key is found in time proportional to the entries the term reads.
 */
final class Occurrence private (val term: Expr, val levels: Option[LevelSubstitution], val entries: Vector[Entry]) {
  override def equals(other: Any): Boolean = other match {
    case that: Occurrence => entries == that.entries && levels == that.levels &&
      LooseRenaming.equivalent(term, that.term)
    case _ => false
  }

  override def hashCode: Int = {
    MurmurHash3.orderedHash(
      List(java.lang.Long.hashCode(term.shapeHash), levels.##, entries.##),
      MurmurHash3.productSeed
    )
  }
}

object Occurrence {
  def of(term: Expr, env: Env): Occurrence = {
    Occurrence(term, Option.when(term.hasLevelParams)(env.levels), term.looseBVars.toVector.map(env.entry))
  }
}
