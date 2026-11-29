ThisBuild / scalaVersion := "3.8.4"
ThisBuild / organization := "scalean"
ThisBuild / version := "0.1.0-SNAPSHOT"

lazy val root = rootProject
  .settings(
    name := "scalean-kernel",
    scalacOptions ++= Seq("-deprecation", "-feature", "-unchecked", "-Wunused:all", "-Werror"),
    libraryDependencies ++= Seq(
      "org.scala-lang" %% "toolkit" % "0.9.2",
      "com.github.scopt" %% "scopt" % "4.1.0",
      "org.scalameta" %% "munit" % "1.3.6" % Test,
      "org.scalameta" %% "munit-scalacheck" % "1.3.1" % Test
    ),
    Compile / mainClass := Some("scalean.cli.Main"),
    Test / fork := true,
    run / fork := true,
    run / connectInput := true
  )
