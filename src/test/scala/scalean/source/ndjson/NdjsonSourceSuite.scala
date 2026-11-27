package scalean.source.ndjson

import java.io.ByteArrayInputStream
import java.nio.charset.StandardCharsets

import munit.FunSuite

import scalean.kernel.environment.{ConstantInfo, ReducibilityHints}
import scalean.kernel.term.{Expr, Level, Literal, Name}
import scalean.source.{RecordProblem, SourceDeclaration, SourceError, TableKind}
import scalean.util.Result

final class NdjsonSourceSuite extends FunSuite {
  private val meta =
    """{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"x","version":"4.36.0"}}}"""

  private def read(lines: String*): Result[Vector[SourceDeclaration], SourceError] = {
    val bytes = lines.mkString("\n").getBytes(StandardCharsets.UTF_8)
    NdjsonSource.fromStream(new ByteArrayInputStream(bytes)).fold(Vector.empty[SourceDeclaration]) {
      (seen, declaration) =>
        Result.Ok(seen :+ declaration)
    }
  }

  private def declarations(lines: String*): Vector[SourceDeclaration] = read(lines*) match {
    case Result.Ok(found) => found
    case Result.Err(error) => fail(error.toString)
  }

  test("an axiom resolves through the name, level and expression tables") {
    val found = declarations(
      meta,
      """{"in":1,"str":{"pre":0,"str":"foo"}}""",
      """{"il":1,"succ":0}""",
      """{"ie":0,"sort":1}""",
      """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"""
    )
    assertEquals(found.head, SourceDeclaration.Header("3.1.0", Some("lean4export"), Some("4.36.0")))
    found(1) match {
      case SourceDeclaration.Constant(axiom: ConstantInfo.Axiom) => {
        assertEquals(axiom.name, Name.of("foo"))
        assertEquals(axiom.tpe, Expr.Sort(Level.one))
      }
      case other => fail(s"unexpected $other")
    }
  }

  test("indices may be sparse and out of order") {
    val found = declarations(
      meta,
      """{"in":7,"str":{"pre":0,"str":"foo"}}""",
      """{"il":9,"succ":0}""",
      """{"il":3,"succ":9}""",
      """{"ie":4,"sort":3}""",
      """{"axiom":{"isUnsafe":false,"levelParams":[],"name":7,"type":4}}"""
    )
    assertEquals(found(1).asInstanceOf[SourceDeclaration.Constant].constant.tpe, Expr.Sort(Level.ofNat(2)))
  }

  test("metadata annotations are dropped and literals decoded") {
    val found = declarations(
      meta,
      """{"in":1,"str":{"pre":0,"str":"n"}}""",
      """{"ie":0,"natVal":"123456789012345678901234567890"}""",
      """{"ie":1,"mdata":{"expr":0,"data":{"k":{"weird":[1,2,{}]}}}}""",
      """{"ie":2,"strVal":"é€😀\n"}""",
      """{"in":2,"str":{"pre":0,"str":"T"}}""",
      """{"ie":3,"const":{"name":2,"us":[]}}""",
      """{"def":{"all":[1],"hints":{"regular":3},"levelParams":[],"name":1,"safety":"safe","type":3,"value":1}}""",
      """{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":3,"value":2}}"""
    )
    val first = found(1).asInstanceOf[SourceDeclaration.Constant].constant.asInstanceOf[ConstantInfo.Definition]
    assertEquals(first.body.toString, "123456789012345678901234567890")
    assertEquals(first.hints, ReducibilityHints.Regular(3))
    val second = found(2).asInstanceOf[SourceDeclaration.Constant].constant.asInstanceOf[ConstantInfo.Definition]
    assertEquals(second.body, Expr.Lit(Literal.StringValue("é€😀\n")))
    assertEquals(second.hints, ReducibilityHints.Abbrev)
  }

  test("blank lines are skipped and lines are numbered as in the file") {
    assertEquals(
      read(meta, "", """{"ie":0,"sort":5}"""),
      Result.Err(SourceError.UndefinedReference(3, TableKind.Level, 5))
    )
  }

  test("unexpected fields are malformed records") {
    read(meta, """{"in":1,"str":{"pre":0,"str":"foo","extra":1}}""") match {
      case Result.Err(SourceError.Malformed(record, _)) => assertEquals(record, 2L)
      case other => fail(s"unexpected $other")
    }
  }

  test("record shapes are validated") {
    assertEquals(
      read(meta, """{"in":1,"str":{"pre":0,"str":"a"},"num":{"pre":0,"i":1}}"""),
      Result.Err(SourceError.InvalidRecord(2, RecordProblem.SeveralKinds(List("str", "num"))))
    )
    assertEquals(
      read(meta, """{"str":{"pre":0,"str":"a"}}"""),
      Result.Err(SourceError.InvalidRecord(2, RecordProblem.MissingIndex("str")))
    )
    assertEquals(
      read(meta, """{"ie":0,"natVal":"-1"}"""),
      Result.Err(SourceError.InvalidRecord(2, RecordProblem.InvalidNumeral("-1")))
    )
    read(meta, """{"ie":0,"lam":{"binderInfo":"weird","body":0,"name":0,"type":0}}""") match {
      case Result.Err(SourceError.Malformed(line, _)) => assertEquals(line, 2L)
      case other => fail(s"unexpected $other")
    }
  }

  test("references must be defined before use and definitions unique") {
    assertEquals(read(meta, """{"ie":0,"sort":5}"""), Result.Err(SourceError.UndefinedReference(2, TableKind.Level, 5)))
    assertEquals(
      read(meta, """{"in":1,"str":{"pre":0,"str":"a"}}""", """{"in":1,"str":{"pre":0,"str":"b"}}"""),
      Result.Err(SourceError.DuplicateDefinition(3, TableKind.Name, 1))
    )
    assertEquals(
      read(meta, """{"il":0,"succ":0}"""),
      Result.Err(SourceError.DuplicateDefinition(2, TableKind.Level, 0))
    )
  }

  test("other format versions are unsupported") {
    assertEquals(
      read("""{"meta":{"format":{"version":"4.0.0"}}}"""),
      Result.Err(SourceError.UnsupportedFormat("4.0.0"))
    )
    assertEquals(
      read("""{"meta":{"format":{"version":"3.0.0"}}}"""),
      Result.Err(SourceError.UnsupportedFormat("3.0.0"))
    )
  }
}
