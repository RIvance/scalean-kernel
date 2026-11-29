package scalean.cli

import java.nio.file.Path

import scopt.{OParser, Read}

import scalean.kernel.contract.KernelConfig

/**
 * The options of a run.
 *
 * @param input the export to check; `None` reads standard input
 * @param config the kernel's options
 * @param stackSize the stack size of each checking thread, in bytes
 * @param jobs how many declarations are checked at once
 * @param verbose whether to report what was checked on standard error
 */
final case class Options(input: Option[Path], config: KernelConfig, stackSize: Long, jobs: Int, verbose: Boolean)

object CommandLine {
  val command: String = "scalean-kernel"

  /** The command line names standard input as `-`. */
  val standardInput: String = "-"

  /**
   * The default stack of the checking thread. Checking recurses as deep as terms are nested; the
   * stack is reserved, not committed, so a generous default costs only address space.
   */
  val defaultStackSize: Long = 1L << 30

  /** By default, as many declarations are checked at once as the machine has processors. */
  def defaultJobs: Int = Runtime.getRuntime.availableProcessors

  /** The exit code of an invalid command line, distinct from every verdict. */
  val usageExitCode: Int = 64

  private def defaults: Options = Options(None, KernelConfig.default, defaultStackSize, defaultJobs, verbose = false)

  /** A `Nat` literal bound in bytes, as a kernel configuration. */
  private given Read[KernelConfig] = Read.reads { bytes =>
    KernelConfig.of(bytes.toLong).getOrElse {
      throw new IllegalArgumentException(s"the bound must lie between 1 and ${KernelConfig.largestNatLiteralByteLimit}")
    }
  }

  private val parser: OParser[Unit, Options] = {
    val builder = OParser.builder[Options]
    import builder.*
    OParser.sequence(
      programName(command),
      head(command, "checks Lean 4 environments exported by lean4export"),
      opt[KernelConfig]("nat-literal-limit")
        .valueName("BYTES")
        .text(
          s"the largest Nat literal the kernel accepts or computes (default ${defaults.config.natLiteralByteLimit})"
        )
        .action((config, options) => options.copy(config = config)),
      opt[Long]("stack-size")
        .valueName("BYTES")
        .text(s"the stack size of each checking thread (default $defaultStackSize)")
        .validate(bytes => if bytes > 0 then success else failure("the stack size must be positive"))
        .action((bytes, options) => options.copy(stackSize = bytes)),
      opt[Int]("jobs")
        .valueName("N")
        .text(s"how many declarations are checked at once (default: the number of processors, $defaultJobs)")
        .validate(jobs => if jobs > 0 then success else failure("the number of jobs must be positive"))
        .action((jobs, options) => options.copy(jobs = jobs)),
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
