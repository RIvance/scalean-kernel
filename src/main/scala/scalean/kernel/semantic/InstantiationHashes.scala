package scalean.kernel.semantic

import scalean.kernel.term.{Expr, StructuralHash}
import scalean.util.{IdentityKey, Memo}

/**
 * The structural hashes of instantiated terms (`StructuralHash`): of terms with an environment
 * substituted for their loose bound variables, as the reference's instantiation builds them, found
 * without building the terms. The table remembers the hash of each node under each environment at
 * each binder depth: environments never change their entries, so a hash never changes, and every
 * node shared within one environment is hashed once. A node that reads neither the entries nor the
 * universe instantiation keeps its own hash. The table belongs to the one hash computation that
 * makes it.
 */
final class InstantiationHashes {
  private val hashes = Memo[(IdentityKey[Expr], IdentityKey[Env], Int), Long]()

  /** The hash of `term` with `env` substituted for its loose bound variables beyond its first `binders`. */
  def of(term: Expr, env: Env, binders: Int): Long = {
    if term.looseBVarRange <= binders && !term.hasLevelParams then term.structuralHash
    else hashes((IdentityKey(term), IdentityKey(env), binders))(node(term, env, binders))
  }

  private def node(term: Expr, env: Env, binders: Int): Long = term match {
    case Expr.BVar(index) => {
      if index < binders then StructuralHash.boundVariable(index) else env.entry(index - binders).value.structuralHash
    }
    case Expr.FVar(local) => StructuralHash.freeVariable(local)
    case Expr.Sort(level) => StructuralHash.sort(level.instantiate(env.levels))
    case Expr.Const(name, levels) => StructuralHash.constant(name, levels.map(_.instantiate(env.levels)))
    case Expr.App(function, argument) => {
      StructuralHash.application(of(function, env, binders), of(argument, env, binders))
    }
    case Expr.Lambda(_, domain, body, _) => StructuralHash.lambda(of(domain, env, binders), of(body, env, binders + 1))
    case Expr.Pi(_, domain, body, _) => StructuralHash.pi(of(domain, env, binders), of(body, env, binders + 1))
    case Expr.Let(_, tpe, value, body) => {
      StructuralHash.let(of(tpe, env, binders), of(value, env, binders), of(body, env, binders + 1))
    }
    case Expr.Lit(literal) => StructuralHash.literal(literal)
    case Expr.Projection(structure, field, struct) => {
      StructuralHash.projection(structure, field, of(struct, env, binders))
    }
  }
}
