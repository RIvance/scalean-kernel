# scalean-kernel

An independent implementation of the Lean 4 kernel in Scala 3. It checks Lean environments
exported in the [lean4export](https://github.com/leanprover/lean4export) NDJSON format: it
re-checks every declaration against Lean's type theory and regenerates everything the kernel
derives (inductive types' constructors and recursors, the quotient package) instead of trusting
the export.

## Documentation

- [docs/design.md](docs/design.md): architecture, representations, algorithms and rules, and the
  deviations from Lean's reference kernel.
- [STYLE.md](STYLE.md): Scala style.

## Building

The sbt build requires JDK 21 and sbt (the build pins sbt 2.0.9 and Scala 3.8.4).

```sh
sbt compile
sbt test
sbt scalafmtCheckAll
```

A Gradle build compiles the same sources with the same options into a native executable, with
GraalVM Native Image. It requires Gradle 9 and GraalVM, found through `GRAALVM_HOME`.

```sh
gradle test            # the test suites, through munit's JUnit runner
gradle nativeCompile   # the executable build/native/nativeCompile/scalean
```

`flake.nix` provides a development shell with JDK 21, Gradle and sbt. `JAVA_HOME` is the JDK, which
sbt and Gradle run on; `GRAALVM_HOME` is GraalVM, which only the native build uses:

```sh
nix develop
nix develop --command gradle nativeCompile
```

## Usage

```sh
sbt "run [--nat-literal-limit BYTES] [--stack-size BYTES] [--jobs N] [--verbose] FILE|-"
```

The checker reads an NDJSON export from `FILE` (or standard input for `-`), prints its verdict
(`accepted`, `rejected`, `declined` or `error`) and exits with 0, 1, 2 or 3 respectively, or 64
for an invalid command line; diagnostics go to standard error. `--jobs N` checks up to `N`
declarations at once, by default as many as there are processors; the verdict does not depend on
it. sbt forwards standard input to the checker when it runs in the foreground:

```sh
sbt --server "run -" < export.ndjson
```

The native executable takes the same arguments, reads the same input and gives the same output
and exit codes:

```sh
build/native/nativeCompile/scalean [--nat-literal-limit BYTES] [--stack-size BYTES] [--jobs N] [--verbose] FILE|-
```
