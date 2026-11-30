package scalean.kernel.semantic

import scalean.kernel.term.{Expr, NodeMemo, StructuralHash}

/**
 * The structural hashes of instantiated terms (`StructuralHash`): of terms with `env` substituted
 * for their loose bound variables, as the reference's instantiation builds them, found without
 * building the terms. One computation hashes under one environment, whose entries never change,
 * so it remembers the hash of each node at each binder depth, and every node shared within the
 * environment is hashed once. A node that reads neither the entries nor the universe instantiation
 * keeps its own hash. The table belongs to the one hash computation that makes it.
 */
final class InstantiationHashes(env: Env) {
  private val hashes = NodeMemo[Long]()

  /** The hash of `term` with the environment substituted for its loose bound variables beyond its first `binders`. */
  def of(term: Expr, binders: Int): Long = {
    if term.looseBVarRange <= binders && !term.hasLevelParams then term.structuralHash
    else hashes(term, binders)(node(term, binders))
  }

  private def node(term: Expr, binders: Int): Long = term match {
    case Expr.BVar(index) => {
      if index < binders then StructuralHash.boundVariable(index) else env.entry(index - binders).value.structuralHash
    }
    case Expr.FVar(local) => StructuralHash.freeVariable(local)
    case Expr.Sort(level) => StructuralHash.sort(level.instantiate(env.levels))
    case Expr.Const(name, levels) => StructuralHash.constant(name, levels.map(_.instantiate(env.levels)))
    case Expr.App(function, argument) => StructuralHash.application(of(function, binders), of(argument, binders))
    case Expr.Lambda(_, domain, body, _) => StructuralHash.lambda(of(domain, binders), of(body, binders + 1))
    case Expr.Pi(_, domain, body, _) => StructuralHash.pi(of(domain, binders), of(body, binders + 1))
    case Expr.Let(_, tpe, value, body) =>
      StructuralHash.let(of(tpe, binders), of(value, binders), of(body, binders + 1))
    case Expr.Lit(literal) => StructuralHash.literal(literal)
    case Expr.Projection(structure, field, struct) => StructuralHash.projection(structure, field, of(struct, binders))
  }
}
