package scalean.cli

import java.nio.file.Path

import picocli.CommandLine as Picocli
import picocli.CommandLine.Model.{CommandSpec, OptionSpec, PositionalParamSpec}
import picocli.CommandLine.ParameterException

import scalean.kernel.contract.KernelConfig
import scalean.util.Result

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

/** What a command line asks for: a check, or the usage text. */
enum Request {
  case Check(options: Options)
  case Usage(text: String)
}

/** A command line that asks for nothing that can be done, and why. */
final case class UsageError(message: String)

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

  /** The exit code after the usage text is printed on request. */
  val usageTextExitCode: Int = 0

  /** What follows the message of a usage error on standard error. */
  val usageHint: String = "Try --help for more information."

  private object Names {
    val natLiteralLimit = "--nat-literal-limit"
    val stackSize = "--stack-size"
    val jobs = "--jobs"
    val verbose = "--verbose"
    val help = "--help"
  }

  /**
   * The command line's grammar, built by picocli's model rather than read from annotations, so that
   * no class of the program is inspected by reflection. picocli's model records what it parses, so
   * each parse builds its own.
   */
  private def specification: CommandSpec = {
    val spec = CommandSpec.create().name(command)
    spec.usageMessage().header(s"$command checks Lean 4 environments exported by lean4export").sortOptions(false)
    def option(name: String, label: String, valueType: Class[?], description: String): OptionSpec = {
      OptionSpec.builder(name).paramLabel(label).`type`(valueType).description(description).build()
    }
    spec.addOption(option(
      Names.natLiteralLimit,
      "BYTES",
      classOf[java.lang.Long],
      s"the largest Nat literal the kernel accepts or computes (default ${KernelConfig.default.natLiteralByteLimit})"
    ))
    spec.addOption(option(
      Names.stackSize,
      "BYTES",
      classOf[java.lang.Long],
      s"the stack size of each checking thread (default $defaultStackSize)"
    ))
    spec.addOption(option(
      Names.jobs,
      "N",
      classOf[java.lang.Integer],
      s"how many declarations are checked at once (default: the number of processors, $defaultJobs)"
    ))
    spec.addOption(OptionSpec.builder(Names.verbose).description("report what was checked on standard error").build())
    spec.addOption(OptionSpec.builder(Names.help).usageHelp(true).description("print this usage text").build())
    spec.addPositional(
      PositionalParamSpec.builder()
        .paramLabel("FILE|-")
        .`type`(classOf[String])
        .index("0")
        .arity("1")
        .required(true)
        .description("the NDJSON export to check, or - for standard input")
        .build()
    )
    spec
  }

  /** What the command line asks for, or why it asks for nothing that can be done. */
  def parse(arguments: Seq[String]): Result[Request, UsageError] = {
    val parser = Picocli(specification)
    try {
      val parsed = parser.parseArgs(arguments*)
      if parsed.isUsageHelpRequested then Result.Ok(Request.Usage(parser.getUsageMessage))
      else {
        def matched[T](name: String): Option[T] = Option(parsed.matchedOption(name)).map(_.getValue[T])
        val file = parsed.matchedPositionalValue[String](0, standardInput)
        for {
          config <- natLiteralLimit(matched[java.lang.Long](Names.natLiteralLimit).map(_.longValue))
          stackSize <-
            positive(matched[java.lang.Long](Names.stackSize).fold(defaultStackSize)(_.longValue), "the stack size")
          jobs <-
            positive(matched[java.lang.Integer](Names.jobs).fold(defaultJobs)(_.intValue).toLong, "the number of jobs")
        } yield Request.Check(Options(
          Option.when(file != standardInput)(Path.of(file)),
          config,
          stackSize,
          jobs.toInt,
          parsed.hasMatchedOption(Names.verbose)
        ))
      }
    } catch {
      case problem: ParameterException => Result.Err(UsageError(problem.getMessage))
    }
  }

  /** The kernel's options for a `Nat` literal bound in bytes, or the default without one. */
  private def natLiteralLimit(bytes: Option[Long]): Result[KernelConfig, UsageError] = bytes match {
    case None => Result.Ok(KernelConfig.default)
    case Some(limit) => {
      KernelConfig.of(limit) match {
        case Some(config) => Result.Ok(config)
        case None => {
          val bound = s"the bound must lie between 1 and ${KernelConfig.largestNatLiteralByteLimit}"
          Result.Err(UsageError(s"Invalid value for option '${Names.natLiteralLimit}': $limit: $bound"))
        }
      }
    }
  }

  private def positive(value: Long, what: String): Result[Long, UsageError] = {
    if value > 0 then Result.Ok(value) else Result.Err(UsageError(s"$what must be positive"))
  }
}
