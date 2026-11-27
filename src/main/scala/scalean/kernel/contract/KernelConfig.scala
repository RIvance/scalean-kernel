package scalean.kernel.contract

import scalean.kernel.term.Natural

/**
 * Options of kernel operations.
 *
 * @param natLiteralByteLimit the largest `Nat` literal, in bytes, that the kernel accepts or
 *   computes; reaching it is a resource limit, not an error in the declaration
 */
final case class KernelConfig(natLiteralByteLimit: Long) {
  require(
    natLiteralByteLimit > 0 && natLiteralByteLimit <= KernelConfig.largestNatLiteralByteLimit,
    s"the Nat literal limit must lie between 1 and ${KernelConfig.largestNatLiteralByteLimit} bytes"
  )

  def natLiteralBitLimit: Long = natLiteralByteLimit * 8

  def admitsNatLiteral(value: Natural): Boolean = value.bitLength <= natLiteralBitLimit
}

object KernelConfig {

  /** Natural numbers are `BigInt`s, whose size the platform limits to `Int.MaxValue` bits. */
  val largestNatLiteralByteLimit: Long = Int.MaxValue / 8

  /** The default bound of the reference kernel (`LEAN_NAT_MAX_SIZE`): 128 MiB. */
  val default: KernelConfig = KernelConfig(natLiteralByteLimit = 128L * 1024 * 1024)
}
