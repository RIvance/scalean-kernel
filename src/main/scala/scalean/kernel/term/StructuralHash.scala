package scalean.kernel.term

import scala.util.hashing.MurmurHash3

/**
 * The structural hash of terms (`Expr.structuralHash`), node by node: the hash of a node from its
 * own data and the full hashes of its children, ignoring binder names and binder information as
 * alpha-equivalence does. Whatever stands for a term in another representation hashes as that term
 * when its hash is built with these functions.
 *
 * A hash has 64 bits. Along a chain of applications, each node's hash is one fixed function of the
 * hash of the node below it, and a function iterated on b-bit values repeats after about 2^(b/2)
 * steps: from there on, every node of the chain collides with an earlier one, and each comparison
 * of such nodes walks the chain. With 32 bits that happens within tens of thousands of nodes; with
 * 64 bits it lies beyond any term that fits in memory. Each half is a MurmurHash3 hash, seeded by
 * the node kind, of the full hashes of the children.
 */
object StructuralHash {

  /** The kinds of nodes, which seed their hashes. */
  private enum Kind {
    case BVar, FVar, Sort, Const, App, Lambda, Pi, Let, Lit, Projection
  }

  def boundVariable(index: Int): Long = of(Kind.BVar, index)

  def freeVariable(local: Local): Long = of(Kind.FVar, local.id.##)

  def sort(level: Level): Long = of(Kind.Sort, level.##)

  def constant(name: Name, levels: List[Level]): Long = of(Kind.Const, name.##, levels.##)

  def application(function: Long, argument: Long): Long = of(Kind.App, halves(function) ++ halves(argument)*)

  def lambda(domain: Long, body: Long): Long = of(Kind.Lambda, halves(domain) ++ halves(body)*)

  def pi(domain: Long, body: Long): Long = of(Kind.Pi, halves(domain) ++ halves(body)*)

  def let(tpe: Long, value: Long, body: Long): Long = of(Kind.Let, halves(tpe) ++ halves(value) ++ halves(body)*)

  def literal(literal: Literal): Long = of(Kind.Lit, literal.##)

  def projection(structureName: Name, fieldIndex: Int, struct: Long): Long = {
    of(Kind.Projection, structureName.## +: fieldIndex +: halves(struct)*)
  }

  private def halves(hash: Long): List[Int] = List((hash >>> 32).toInt, hash.toInt)

  private def of(kind: Kind, parts: Int*): Long = {
    val high = MurmurHash3.orderedHash(parts, kind.ordinal)
    val low = MurmurHash3.orderedHash(parts, ~kind.ordinal)
    (high.toLong << 32) | Integer.toUnsignedLong(low)
  }
}
