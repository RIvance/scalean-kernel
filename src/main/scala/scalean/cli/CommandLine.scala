package scalean.cli

import java.nio.file.Path

import scopt.OParser

import scalean.kernel.contract.KernelConfig

/**
 * The options of a run.
 *
 * @param input the export to check; `None` reads standard input
 * @param natLiteralByteLimit the bound on `Nat` literals passed to the kernel
 * @param stackSize the stack size of the checking thread, in bytes
 * @param verbose whether to report what was checked on standard error
 */
final case class Options(input: Option[Path], natLiteralByteLimit: Long, stackSize: Long, verbose: Boolean)

object CommandLine {
  val command: String = "scalean-kernel"

  /** The command line names standard input as `-`. */
  val standardInput: String = "-"

  /**
   * The default stack of the checking thread. Checking recurses as deep as terms are nested; the
   * stack is reserved, not committed, so a generous default costs only address space.
   */
  val defaultStackSize: Long = 1L << 30

  /** The exit code of an invalid command line, distinct from every verdict. */
  val usageExitCode: Int = 64

  private val defaults: Options = {
    Options(None, KernelConfig.default.natLiteralByteLimit, defaultStackSize, verbose = false)
  }

  private val parser: OParser[Unit, Options] = {
    val builder = OParser.builder[Options]
    import builder.*
    OParser.sequence(
      programName(command),
      head(command, "checks Lean 4 environments exported by lean4export"),
      opt[Long]("nat-literal-limit")
        .valueName("BYTES")
        .text(s"the largest Nat literal the kernel accepts or computes (default ${defaults.natLiteralByteLimit})")
        .validate { bytes =>
          if bytes > 0 && bytes <= KernelConfig.largestNatLiteralByteLimit then success
          else failure(s"the Nat literal limit must lie between 1 and ${KernelConfig.largestNatLiteralByteLimit}")
        }
        .action((bytes, options) => options.copy(natLiteralByteLimit = bytes)),
      opt[Long]("stack-size")
        .valueName("BYTES")
        .text(s"the stack size of the checking thread (default $defaultStackSize)")
        .validate(bytes => if bytes > 0 then success else failure("the stack size must be positive"))
        .action((bytes, options) => options.copy(stackSize = bytes)),
      opt[Unit]("verbose")
        .text("report what was checked on standard error")
        .action((_, options) => options.copy(verbose = true)),
      help("help").text("print this usage text"),
      arg[String]("FILE|-")
        .text("the NDJSON export to check, or - for standard input")
        .action((file, options) => options.copy(input = Option.when(file != standardInput)(Path.of(file))))
    )
  }

  /** The options, or `None` after scopt has reported the problem on standard error. */
  def parse(arguments: Seq[String]): Option[Options] = OParser.parse(parser, arguments, defaults)
}
