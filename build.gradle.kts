plugins {
    scala
    application
    alias(libs.plugins.graalvm.native)
}

dependencies {
    implementation(libs.scala.library)
    implementation(libs.scala.toolkit)
    implementation(libs.picocli)
    testImplementation(libs.munit)
    testImplementation(libs.munit.scalacheck)
}

tasks.withType<ScalaCompile>().configureEach {
    // Exactly these options: Gradle's own `-deprecation` and `-unchecked` are off, and the class
    // file version is given because Gradle otherwise chooses one of its own.
    scalaCompileOptions.isDeprecation = false
    scalaCompileOptions.isUnchecked = false
    scalaCompileOptions.additionalParameters = listOf(
        "-deprecation",
        "-feature",
        "-unchecked",
        "-Wunused:all",
        "-Werror",
        "-Xunchecked-java-output-version",
        libs.versions.bytecode.get()
    )
}

application {
    mainClass = "scalean.cli.Main"
    applicationName = "scalean"
}

// munit suites run on JUnit 4 through munit's runner.
tasks.test {
    useJUnit()
}

graalvmNative {
    // The image needs no reflection metadata: the command line is a model built in code, and the
    // JSON readers are derived at compile time.
    metadataRepository {
        enabled = false
    }
    binaries {
        named("main") {
            imageName = "scalean"
            buildArgs.addAll(
                // Every argument is the program's own, as on the JVM: `-D…`, `-X…` and `-XX:…`
                // are not taken as options of the image's runtime.
                "-H:+UnlockExperimentalVMOptions",
                "-H:-ParseRuntimeOptions",
                "-H:-UnlockExperimentalVMOptions",
                // Scala's lazy values use `sun.misc.Unsafe`; the image allows it without printing
                // the deprecation warning of the class library on standard error.
                "-Dsun.misc.unsafe.memory.access=allow"
            )
        }
    }
}
