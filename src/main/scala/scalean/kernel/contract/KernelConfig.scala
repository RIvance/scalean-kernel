package scalean.kernel.contract

import scalean.kernel.term.Natural

/**
 * Options of kernel operations, made by `KernelConfig.of` or taken from `KernelConfig.default`.
 *
 * @param natLiteralByteLimit the largest `Nat` literal, in bytes, that the kernel accepts or
 *   computes; reaching it is a resource limit, not an error in the declaration
 */
final case class KernelConfig private (natLiteralByteLimit: Long) {
  def natLiteralBitLimit: Long = natLiteralByteLimit * 8

  def admitsNatLiteral(value: Natural): Boolean = value.bitLength <= natLiteralBitLimit
}

object KernelConfig {

  /** Natural numbers are `BigInt`s, whose size the platform limits to `Int.MaxValue` bits. */
  val largestNatLiteralByteLimit: Long = Int.MaxValue / 8

  /** A configuration, if the literal bound lies between 1 and `largestNatLiteralByteLimit` bytes. */
  def of(natLiteralByteLimit: Long): Option[KernelConfig] = {
    Option.when(natLiteralByteLimit > 0 && natLiteralByteLimit <= largestNatLiteralByteLimit) {
      new KernelConfig(natLiteralByteLimit)
    }
  }

  /** The default bound of the reference kernel (`LEAN_NAT_MAX_SIZE`): 128 MiB. */
  val default: KernelConfig = new KernelConfig(128L * 1024 * 1024)
}
