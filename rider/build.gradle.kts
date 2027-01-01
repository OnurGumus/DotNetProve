plugins {
    kotlin("jvm") version "2.4.21"
    id("org.jetbrains.intellij.platform") version "2.20.1"
}

version = "0.1.0"
repositories {
    mavenCentral()
    intellijPlatform { defaultRepositories() }
}
dependencies {
    intellijPlatform {
        val home = providers.environmentVariable("RIDER_HOME").orNull ?: "/Applications/Rider.app".takeIf { file(it).exists() }
        if (home != null) local(home) else rider("2026.3.2.1")
        pluginVerifier()
        testFramework(org.jetbrains.intellij.platform.gradle.TestFrameworkType.Platform)
    }
    testImplementation(kotlin("test"))
}

kotlin {
    jvmToolchain(25)
    compilerOptions { jvmDefault.set(org.jetbrains.kotlin.gradle.dsl.JvmDefaultMode.NO_COMPATIBILITY) }
}
intellijPlatform {
    pluginVerification { ides { current() } }
    pluginConfiguration {
        ideaVersion { sinceBuild = "263" }
    }
}

// Use the same compiler inputs, proof-only MSBuild imports and solver as the VSIX.
val platforms = listOf("osx-arm64", "osx-x64", "linux-arm64", "linux-x64", "win-arm64", "win-x64")

fun buildTool(name: String, projectPath: String) = tasks.register<Exec>(name) {
    commandLine("dotnet", "build", projectPath, "-c", "Release", "--nologo",
        "-o", layout.buildDirectory.dir(name).get().asFile, "-p:UseAppHost=false",
        "-p:RuntimeIdentifiers=", "-p:Z3Rid=any", "-p:DebugType=None", "-p:SatelliteResourceLanguages=en")
}
val prover = buildTool("buildProver", "../src/DotNetProve")
val worker = buildTool("buildWorker", "../vscode/worker/ProofBuild.csproj")
val bundle by tasks.registering(Sync::class) {
    dependsOn(prover, worker)
    into(layout.buildDirectory.dir("bundle"))
    from("../LICENSE", "../vscode/DotNetProve.targets", "../vscode/DotNetProve.props")
    into("tool") {
        from(layout.buildDirectory.dir("buildProver"))
        from(layout.buildDirectory.dir("buildWorker")) { include("ProofBuild.dll") }
        for (rid in platforms) from("../z3/$rid") { into("z3/$rid") }
    }
    doFirst {
        for (rid in platforms) {
            val solver = if (rid.startsWith("win")) "z3.exe" else "z3"
            require(file("../z3/$rid/$solver").isFile && file("../z3/$rid/z3-LICENSE.txt").isFile) {
                "Missing Z3 for $rid. Run scripts/fetch-z3.sh in the repository root."
            }
        }
    }
}
tasks.withType<org.jetbrains.intellij.platform.gradle.tasks.PrepareSandboxTask>().configureEach {
    from(bundle) { into(rootProject.name) }
}
// Test the exact layout and binaries delivered by Install Plugin from Disk.
val unpackPlugin by tasks.registering(Sync::class) {
    dependsOn(tasks.buildPlugin)
    from(zipTree(tasks.buildPlugin.get().archiveFile))
    into(layout.buildDirectory.dir("installed"))
}
tasks.test {
    dependsOn(unpackPlugin)
    inputs.files(unpackPlugin)
    systemProperty("bundle", layout.buildDirectory.dir("installed/DotNetProve").get().asFile)
}
