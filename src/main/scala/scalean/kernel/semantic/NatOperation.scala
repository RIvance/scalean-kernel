package scalean.kernel.semantic

import scalean.kernel.contract.{KernelConfig, ResourceLimit}
import scalean.kernel.term.{KnownNames, Leaf, Literal, Name, Natural}
import scalean.util.Result

/**
 * The binary `Nat` operations the kernel evaluates on literals, each with Lean's semantics.
 *
 * Results must fit the configured literal size. `pow` and `shiftLeft` can produce results vastly
 * larger than their arguments, so they are refused before evaluation when the size of the result,
 * known from the sizes of the arguments, exceeds the bound.
 */
enum NatOperation(val constantName: Name) {
  case Add extends NatOperation(KnownNames.natAdd)
  case Sub extends NatOperation(KnownNames.natSub)
  case Mul extends NatOperation(KnownNames.natMul)
  case Div extends NatOperation(KnownNames.natDiv)
  case Mod extends NatOperation(KnownNames.natMod)
  case Gcd extends NatOperation(KnownNames.natGcd)
  case Beq extends NatOperation(KnownNames.natBeq)
  case Ble extends NatOperation(KnownNames.natBle)
  case Land extends NatOperation(KnownNames.natLand)
  case Lor extends NatOperation(KnownNames.natLor)
  case Xor extends NatOperation(KnownNames.natXor)
  case ShiftLeft extends NatOperation(KnownNames.natShiftLeft)
  case ShiftRight extends NatOperation(KnownNames.natShiftRight)
  case Pow extends NatOperation(KnownNames.natPow)

  def evaluate(left: Natural, right: Natural, config: KernelConfig): Result[Leaf, ResourceLimit] = this match {
    case Add => NatOperation.literal(left.plus(right), config)
    case Sub => NatOperation.literal(left.monus(right), config)
    case Mul => NatOperation.literal(left.times(right), config)
    case Div => NatOperation.literal(left.divide(right), config)
    case Mod => NatOperation.literal(left.modulo(right), config)
    case Gcd => NatOperation.literal(left.gcd(right), config)
    case Beq => Result.Ok(NatOperation.boolean(left == right))
    case Ble => Result.Ok(NatOperation.boolean(left.isAtMost(right)))
    case Land => NatOperation.literal(left.bitwiseAnd(right), config)
    case Lor => NatOperation.literal(left.bitwiseOr(right), config)
    case Xor => NatOperation.literal(left.bitwiseXor(right), config)
    case ShiftRight => NatOperation.literal(left.shiftRight(right), config)
    case ShiftLeft => {
      if left.isZero then NatOperation.literal(left, config)
      else
        NatOperation.withinBound(BigInt(left.bitLength) + right.toBigInt, config)(left.shiftLeft(right.toIntOption.get))
    }
    case Pow => {
      if right.isZero then NatOperation.literal(Natural.one, config)
      else if left.isAtMost(Natural.one) then NatOperation.literal(left, config)
      else {
        val resultBits = BigInt(left.bitLength - 1) * right.toBigInt + 1
        NatOperation.withinBound(resultBits, config)(left.power(right.toIntOption.get))
      }
    }
  }
}

object NatOperation {
  private val byName: Map[Name, NatOperation] = values.map(operation => operation.constantName -> operation).toMap

  def named(name: Name): Option[NatOperation] = byName.get(name)

  /** A literal, if it fits the configured size. */
  def literal(value: Natural, config: KernelConfig): Result[Leaf, ResourceLimit] = {
    if config.admitsNatLiteral(value) then Result.Ok(Leaf.Lit(Literal.NatValue(value)))
    else Result.Err(ResourceLimit.NatLiteralSize(value.byteSize, config.natLiteralByteLimit))
  }

  /**
   * Evaluates only if `resultBits`, a lower bound on the size of the result, fits the configured
   * size. The second argument of `pow` and `shiftLeft` is at most that bound, hence fits an `Int`
   * whenever the evaluation runs; the exact result is checked again.
   */
  private def withinBound(
    resultBits: BigInt,
    config: KernelConfig
  )(evaluation: => Natural): Result[Leaf, ResourceLimit] = {
    if resultBits > config.natLiteralBitLimit then {
      Result.Err(ResourceLimit.NatLiteralSize(
        ((resultBits + 7) / 8).min(Long.MaxValue).toLong,
        config.natLiteralByteLimit
      ))
    } else {
      literal(evaluation, config)
    }
  }

  private def boolean(value: Boolean): Leaf = {
    Leaf.Constant(if value then KnownNames.boolTrue else KnownNames.boolFalse, Nil)
  }
}
