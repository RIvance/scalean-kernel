package scalean.source.ndjson

import java.io.ByteArrayInputStream
import java.nio.charset.StandardCharsets

import munit.FunSuite

import scalean.kernel.environment.{ConstantInfo, ReducibilityHints}
import scalean.kernel.term.{Expr, Level, Literal, Name}
import scalean.source.{Provenance, SourceDeclaration, SourceError}
import scalean.util.Result

final class NdjsonSourceSuite extends FunSuite {
  private val meta =
    """{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"x","version":"4.36.0"}}}"""

  private def read(lines: String*): Result[(Provenance, Vector[SourceDeclaration]), SourceError] = {
    val bytes = lines.mkString("\n").getBytes(StandardCharsets.UTF_8)
    NdjsonSource.fromStream(new ByteArrayInputStream(bytes)).fold(Vector.empty[SourceDeclaration]) {
      (seen, declaration) =>
        Result.Ok(seen :+ declaration)
    }
  }

  private def declarations(lines: String*): Vector[SourceDeclaration] = read(lines*) match {
    case Result.Ok((_, found)) => found
    case Result.Err(error) => fail(error.toString)
  }

  private def problem(found: NdjsonProblem): Result[Nothing, SourceError] = Result.Err(SourceError.Invalid(found))

  test("an axiom resolves through the name, level and expression tables") {
    val found = declarations(
      meta,
      """{"in":1,"str":{"pre":0,"str":"foo"}}""",
      """{"il":1,"succ":0}""",
      """{"ie":0,"sort":1}""",
      """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"""
    )
    found.head match {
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
    assertEquals(found(0).asInstanceOf[SourceDeclaration.Constant].constant.tpe, Expr.Sort(Level.ofNat(2)))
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
    val first = found(0).asInstanceOf[SourceDeclaration.Constant].constant.asInstanceOf[ConstantInfo.Definition]
    assertEquals(first.body.toString, "123456789012345678901234567890")
    assertEquals(first.hints, ReducibilityHints.Regular(3))
    val second = found(1).asInstanceOf[SourceDeclaration.Constant].constant.asInstanceOf[ConstantInfo.Definition]
    assertEquals(second.body, Expr.Lit(Literal.StringValue("é€😀\n")))
    assertEquals(second.hints, ReducibilityHints.Abbrev)
  }

  test("blank lines are skipped and lines are numbered as in the file") {
    assertEquals(
      read(meta, "", """{"ie":0,"sort":5}"""),
      problem(NdjsonProblem.UndefinedReference(3, TableKind.Level, 5))
    )
  }

  test("unexpected fields are malformed records") {
    read(meta, """{"in":1,"str":{"pre":0,"str":"foo","extra":1}}""") match {
      case Result.Err(SourceError.Invalid(NdjsonProblem.Malformed(record, _))) => assertEquals(record, 2L)
      case other => fail(s"unexpected $other")
    }
  }

  test("record shapes are validated") {
    assertEquals(
      read(meta, """{"in":1,"str":{"pre":0,"str":"a"},"num":{"pre":0,"i":1}}"""),
      problem(NdjsonProblem.InvalidRecord(2, RecordProblem.SeveralKinds(List("str", "num"))))
    )
    assertEquals(
      read(meta, """{"str":{"pre":0,"str":"a"}}"""),
      problem(NdjsonProblem.InvalidRecord(2, RecordProblem.MissingIndex("str")))
    )
    assertEquals(
      read(meta, """{"ie":0,"natVal":"-1"}"""),
      problem(NdjsonProblem.InvalidRecord(2, RecordProblem.InvalidNumeral("-1")))
    )
    read(meta, """{"ie":0,"lam":{"binderInfo":"weird","body":0,"name":0,"type":0}}""") match {
      case Result.Err(SourceError.Invalid(NdjsonProblem.Malformed(line, _))) => assertEquals(line, 2L)
      case other => fail(s"unexpected $other")
    }
  }

  test("references must be defined before use and definitions unique") {
    assertEquals(read(meta, """{"ie":0,"sort":5}"""), problem(NdjsonProblem.UndefinedReference(2, TableKind.Level, 5)))
    assertEquals(
      read(meta, """{"in":1,"str":{"pre":0,"str":"a"}}""", """{"in":1,"str":{"pre":0,"str":"b"}}"""),
      problem(NdjsonProblem.DuplicateDefinition(3, TableKind.Name, 1))
    )
    assertEquals(
      read(meta, """{"il":0,"succ":0}"""),
      problem(NdjsonProblem.DuplicateDefinition(2, TableKind.Level, 0))
    )
    val ahead = """{"ie":2,"sort":0}"""
    assertEquals(read(meta, ahead, ahead), problem(NdjsonProblem.DuplicateDefinition(3, TableKind.Expression, 2)))
    val below = List("""{"ie":0,"sort":0}""", """{"ie":1,"sort":0}""")
    assertEquals(
      read((meta +: ahead +: below :+ ahead)*),
      problem(NdjsonProblem.DuplicateDefinition(5, TableKind.Expression, 2))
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

  test("the export begins with its metadata, given once, which records its provenance") {
    assertEquals(read(meta).map(_._1), Result.Ok(Provenance(Some("lean4export"), Some("4.36.0"))))
    assertEquals(read(), problem(NdjsonProblem.MissingMetadata))
    assertEquals(read("""{"in":1,"str":{"pre":0,"str":"a"}}""", meta), problem(NdjsonProblem.MissingMetadata))
    assertEquals(read(meta, meta), problem(NdjsonProblem.RepeatedMetadata(2)))
  }

  test("numerals are ASCII decimal digits") {
    assertEquals(
      read(meta, """{"ie":0,"natVal":"١٢"}"""),
      problem(NdjsonProblem.InvalidRecord(2, RecordProblem.InvalidNumeral("١٢")))
    )
  }
}
