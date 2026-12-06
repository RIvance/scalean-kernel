package scalean.kernel.term

/**
 * A natural number with Lean's `Nat` semantics: arbitrary precision, never negative, and total
 * operations (`x - y = 0` when `y > x`, `x / 0 = 0`, `x % 0 = x`).
 */
opaque type Natural = BigInt

object Natural {
  val zero: Natural = BigInt(0)
  val one: Natural = BigInt(1)

  def from(value: BigInt): Option[Natural] = Option.when(value.signum >= 0)(value)

  def fromLong(value: Long): Option[Natural] = from(BigInt(value))

  /** A natural number written as decimal digits without a sign, in ASCII. */
  def fromDecimal(text: String): Option[Natural] = {
    Option.when(text.nonEmpty && text.forall(digit => digit >= '0' && digit <= '9'))(BigInt(text))
  }

  extension (number: Natural) {
    def toBigInt: BigInt = number

    /**
     * A hash of the number's length in bits and its lowest 64 bits: it reads a bounded part of the
     * number, so it costs one step however large the number is. Numbers that differ only above
     * their lowest 64 bits and have as many bits collide, and are told apart by equality.
     */
    def hash: Int = (number.bitLength, number.toLong).##

    def isZero: Boolean = number.signum == 0
    def bitLength: Long = number.bitLength.toLong
    def byteSize: Long = (bitLength + 7) / 8
    def toIntOption: Option[Int] = Option.when(number.isValidInt)(number.toInt)

    def plus(other: Natural): Natural = number + other
    def monus(other: Natural): Natural = if number <= other then BigInt(0) else number - other
    def times(other: Natural): Natural = number * other
    def divide(other: Natural): Natural = if other.signum == 0 then BigInt(0) else number / other
    def modulo(other: Natural): Natural = if other.signum == 0 then number else number % other
    def gcd(other: Natural): Natural = number.gcd(other)
    def bitwiseAnd(other: Natural): Natural = number & other
    def bitwiseOr(other: Natural): Natural = number | other
    def bitwiseXor(other: Natural): Natural = number ^ other
    def isAtMost(other: Natural): Boolean = number <= other

    /** `number · 2^shift`. */
    def shiftLeft(shift: Int): Natural = number << shift

    /** `⌊number / 2^shift⌋`, zero once the shift exceeds the number's bits. */
    def shiftRight(shift: Natural): Natural = shift.toIntOption.map(number >> _).getOrElse(BigInt(0))

    def power(exponent: Int): Natural = number.pow(exponent)

    def predecessor: Option[Natural] = Option.when(number.signum > 0)(number - 1)
    def successor: Natural = number + 1
    def show: String = number.toString
  }
}
