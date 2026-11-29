package scalean.cli

import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Path}

import scala.jdk.CollectionConverters.*

import munit.FunSuite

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

  private def verdict(lines: Seq[String], arguments: String*): Verdict = {
    val file = Files.createTempFile("scalean", ".ndjson")
    try {
      Files.write(file, lines.asJava, StandardCharsets.UTF_8)
      val options = CommandLine.parse(arguments :+ file.toString).getOrElse(fail(s"invalid arguments $arguments"))
      Check(options).run()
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
    assertEquals(verdict(lines, "--stack-size", (1 << 18).toString), Verdict.InternalError)
  }

  test("the command line takes options and one input") {
    assertEquals(CommandLine.parse(Seq("-")).map(_.input), Some(None))
    assertEquals(
      CommandLine.parse(Seq("--verbose", "in.ndjson")).map(options => (options.input, options.verbose)),
      Some((Some(Path.of("in.ndjson")), true))
    )
    assertEquals(CommandLine.parse(Seq.empty), None)
    assertEquals(CommandLine.parse(Seq("--nat-literal-limit", "0", "in.ndjson")), None)
    assertEquals(CommandLine.parse(Seq("--stack-size", "-1", "in.ndjson")), None)
    assertEquals(CommandLine.parse(Seq("--jobs", "3", "-")).map(_.jobs), Some(3))
    assertEquals(CommandLine.parse(Seq("-")).map(_.jobs), Some(CommandLine.defaultJobs))
    assertEquals(CommandLine.parse(Seq("--jobs", "0", "-")), None)
  }

  test("the verdict does not depend on how many declarations are checked at once") {
    val unknown = List("""{"in":3,"str":{"pre":0,"str":"Missing"}}""", """{"ie":3,"const":{"name":3,"us":[]}}""")
    val exports = List(header +: tables :+ axiomA(0), (header +: tables) ++ unknown :+ axiomA(3))
    exports.foreach { lines =>
      assertEquals(verdict(lines, "--jobs", "1"), verdict(lines, "--jobs", "4"))
    }
  }
}
