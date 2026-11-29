{
  description = "scalean-kernel: a Lean 4 kernel in Scala 3";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.05";

  outputs =
    { nixpkgs, ... }:
    let
      # The systems GraalVM Community Edition is built for.
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "aarch64-darwin"
      ];
      forEachSystem = function: nixpkgs.lib.genAttrs systems (system: function nixpkgs.legacyPackages.${system});
    in
    {
      devShells = forEachSystem (
        pkgs:
        let
          # sbt, Gradle and the JVM build run on a standard JDK; GraalVM only builds the native
          # image, which the Gradle plugin finds through GRAALVM_HOME.
          jdk = pkgs.jdk21;
          graalvm = pkgs.graalvmPackages.graalvm-ce;
        in
        {
          default = pkgs.mkShellNoCC {
            packages = [
              jdk
              (pkgs.gradle_9.unwrapped.override { java = jdk; })
              (pkgs.sbt.override { jre = jdk; })
            ];
            JAVA_HOME = jdk.home;
            GRAALVM_HOME = graalvm.home;
          };
        }
      );
    };
}
