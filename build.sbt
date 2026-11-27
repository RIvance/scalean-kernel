ThisBuild / scalaVersion := "3.8.4"
ThisBuild / organization := "scalean"
ThisBuild / version := "0.1.0-SNAPSHOT"

lazy val root = rootProject
  .settings(
    name := "scalean-kernel",
    scalacOptions ++= Seq("-deprecation", "-feature", "-unchecked", "-Wunused:all", "-Werror"),
    libraryDependencies ++= Seq(
      "com.github.plokhotnyuk.jsoniter-scala" %% "jsoniter-scala-core" % "2.43.0",
      "com.github.plokhotnyuk.jsoniter-scala" %% "jsoniter-scala-macros" % "2.43.0" % "provided",
      "com.github.scopt" %% "scopt" % "4.1.0",
      "org.scalameta" %% "munit" % "1.3.6" % Test,
      "org.scalameta" %% "munit-scalacheck" % "1.3.1" % Test
    ),
    Compile / mainClass := Some("scalean.cli.Main"),
    Test / fork := true,
    run / fork := true,
    run / connectInput := true
  )
