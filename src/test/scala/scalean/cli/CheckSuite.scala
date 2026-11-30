package scalean.cli

import java.io.ByteArrayOutputStream
import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Path}

import scala.jdk.CollectionConverters.*

import munit.FunSuite

import scalean.kernel.term.Name
import scalean.replay.ReplayError
import scalean.util.Result

/** Verdicts of whole checks, from small exports written to temporary files. */
final class CheckSuite extends FunSuite {
  private def meta(version: String): String = {
    s"""{"meta":{"exporter":{"name":"lean4export","version":"$version"},"format":{"version":"$version"},"lean":{"githash":"x","version":"4.36.0"}}}"""
  }

  private val header = meta("3.1.0")

  /** Names `A` (1) and `x` (2); levels 1 and 2; `Sort 1` (0), `Sort 2` (1), `#0` (2). */
  private val tables = List(
    """{"in":1,"str":{"pre":0,"str":"A"}}""",
    """{"in":2,"str":{"pre":0,"str":"x"}}""",
    """{"il":1,"succ":0}""",
    """{"il":2,"succ":1}""",
    """{"ie":0,"sort":1}""",
    """{"ie":1,"sort":2}""",
    """{"ie":2,"bvar":0}"""
  )

  private def axiomA(tpe: Int): String = s"""{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":$tpe}}"""

  /** The options of a command line that asks for a check. */
  private def options(arguments: String*): Option[Options] = CommandLine.parse(arguments) match {
    case Result.Ok(Request.Check(options)) => Some(options)
    case _ => None
  }

  /** The message of a command line that asks for nothing that can be done. */
  private def usageError(arguments: String*): Option[String] = CommandLine.parse(arguments) match {
    case Result.Err(UsageError(message)) => Some(message)
    case _ => None
  }

  private def verdict(lines: Seq[String], arguments: String*): Verdict = {
    val file = Files.createTempFile("scalean", ".ndjson")
    try {
      Files.write(file, lines.asJava, StandardCharsets.UTF_8)
      Check(options(arguments :+ file.toString*).getOrElse(fail(s"invalid arguments $arguments"))).run()
    } finally Files.delete(file)
  }

  test("a valid export is accepted") {
    assertEquals(verdict(header +: tables :+ axiomA(0)), Verdict.Accepted)
  }

  test("an invalid declaration is rejected") {
    val unknown = List("""{"in":3,"str":{"pre":0,"str":"Missing"}}""", """{"ie":3,"const":{"name":3,"us":[]}}""")
    assertEquals(verdict((header +: tables) ++ unknown :+ axiomA(3)), Verdict.Rejected)
    assertEquals(verdict(header +: tables :+ axiomA(0) :+ axiomA(0)), Verdict.Rejected)
  }

  test("an unsupported format version is declined") {
    assertEquals(verdict(meta("9.0.0") +: tables :+ axiomA(0)), Verdict.Declined)
  }

  test("a Nat literal beyond the configured bound is declined, not rejected") {
    // (fun (x : Sort 1) => Sort 1) 300 : the literal is typed before anything else fails
    val application = List(
      """{"ie":3,"lam":{"binderInfo":"default","body":0,"name":2,"type":0}}""",
      """{"ie":4,"natVal":"300"}""",
      """{"ie":5,"app":{"arg":4,"fn":3}}"""
    )
    val lines = (header +: tables) ++ application :+ axiomA(5)
    assertEquals(verdict(lines, "--nat-literal-limit", "1"), Verdict.Declined)
    assertEquals(verdict(lines), Verdict.Rejected)
  }

  test("checking recurses as deep as terms nest, on a stack of the configured size") {
    // (fun (x : Sort 2) => x) applied repeatedly to Sort 1
    val depth = 100000
    val identity = """{"ie":3,"lam":{"binderInfo":"default","body":2,"name":2,"type":1}}"""
    val chain = (1 to depth).map(level =>
      s"""{"ie":${level + 3},"app":{"arg":${if level == 1 then 0 else level + 2},"fn":3}}"""
    )
    val lines = ((header +: tables) :+ identity) ++ chain :+ axiomA(depth + 3)
    assertEquals(verdict(lines), Verdict.Accepted)
    val reported = ByteArrayOutputStream()
    val overflowed = Console.withErr(reported)(verdict(lines, "--stack-size", (1 << 18).toString))
    assertEquals(overflowed, Verdict.InternalError)
    assertEquals(reported.toString(StandardCharsets.UTF_8).trim, s"A: ${Diagnostics.describe(StackOverflowError())}")
  }

  test("a check that exhausts the memory is an internal error, reported under its declaration's name") {
    val crash = ReplayError.Crashed(Name.of("Huge"), OutOfMemoryError())
    assertEquals(Verdict.of(crash), Verdict.InternalError)
    assertEquals(Diagnostics.describe(crash), "Huge: the checker exhausted its memory")
  }

  test("the command line takes options and one input") {
    assertEquals(options("-").map(_.input), Some(None))
    assertEquals(
      options("--verbose", "in.ndjson").map(options => (options.input, options.verbose)),
      Some((Some(Path.of("in.ndjson")), true))
    )
    assertEquals(
      options("-").map(options => (options.verbose, options.stackSize)),
      Some((false, CommandLine.defaultStackSize))
    )
    assertEquals(options("--jobs", "3", "-").map(_.jobs), Some(3))
    assertEquals(options("--jobs=3", "-").map(_.jobs), Some(3))
    assertEquals(options("-").map(_.jobs), Some(CommandLine.defaultJobs))
    assertEquals(options("--stack-size", "4096", "-").map(_.stackSize), Some(4096L))
    assertEquals(options("--nat-literal-limit", "8", "-").map(_.config.natLiteralByteLimit), Some(8L))
  }

  test("a command line that asks for nothing that can be done is a usage error") {
    assert(usageError().isDefined)
    assert(usageError("a.ndjson", "b.ndjson").isDefined)
    assert(usageError("--frobnicate", "in.ndjson").isDefined)
    assert(usageError("--jobs").isDefined)
    assert(usageError("--jobs", "x", "-").isDefined)
    assertEquals(usageError("--jobs", "0", "-"), Some("the number of jobs must be positive"))
    assertEquals(usageError("--stack-size", "-1", "in.ndjson"), Some("the stack size must be positive"))
    assert(usageError("--nat-literal-limit", "0", "in.ndjson").exists(_.contains("the bound must lie between 1 and")))
  }

  test("the usage text describes every option") {
    CommandLine.parse(Seq("--help")) match {
      case Result.Ok(Request.Usage(text)) => {
        List("--nat-literal-limit", "--stack-size", "--jobs", "--verbose", "--help", "FILE|-").foreach { option =>
          assert(text.contains(option), clue((option, text)))
        }
      }
      case other => fail(s"--help gives $other")
    }
  }

  test("the verdict does not depend on how many declarations are checked at once") {
    val unknown = List("""{"in":3,"str":{"pre":0,"str":"Missing"}}""", """{"ie":3,"const":{"name":3,"us":[]}}""")
    val exports = List(header +: tables :+ axiomA(0), (header +: tables) ++ unknown :+ axiomA(3))
    exports.foreach { lines =>
      assertEquals(verdict(lines, "--jobs", "1"), verdict(lines, "--jobs", "4"))
    }
  }
}
