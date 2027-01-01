package novian.dotnetprove

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.listDirectoryEntries
import kotlin.io.path.readText
import kotlin.io.path.writeText
import kotlin.test.*

class RunnerTest {
    private val runner = Runner(Path.of(System.getProperty("bundle")))

    @Test fun packagedSolvers() {
        val bundle = Path.of(System.getProperty("bundle"))
        for ((os, rid) in mapOf("Windows 11" to "win", "Linux" to "linux", "Mac OS X" to "osx")) {
            for ((arch, cpu) in mapOf("aarch64" to "arm64", "amd64" to "x64", "x86_64" to "x64")) {
                val solver = bundle.resolve(solverPath(os, arch))
                assertEquals("$rid-$cpu", solver.parent.fileName.toString())
                assertTrue(Files.size(solver) > 0)
                assertTrue(Files.exists(solver.resolveSibling("z3-LICENSE.txt")))
            }
        }
    }

    @Test fun statuses() {
        assertEquals(Verdict.CONDITIONAL, verdict(true, false, "proved"))
        assertEquals(Verdict.BOUNDED, verdict(true, true, "proved for spans up to 5"))
        assertEquals(Verdict.EXPECTED, verdict(true, false, "failed as expected"))
        assertEquals(Verdict.UNKNOWN, verdict(false, false, "relies on the contract of Something"))
        assertEquals(Verdict.SKIPPED, verdict(false, false, "skipped: unsupported"))
        assertEquals("No proof results", Report().summary)
    }

    @Test fun missingProofsAndAmbiguousProjects() {
        val dir = Files.createTempDirectory("rider-empty").toRealPath()
        try {
            val project = dir.resolve("Empty.csproj")
            project.writeText("""<Project Sdk="Microsoft.NET.Sdk">
                <PropertyGroup><TargetFramework>net10.0</TargetFramework>
                <NuGetAudit>false</NuGetAudit></PropertyGroup></Project>""")
            dir.resolve("Empty.cs").writeText("public static class Empty { public static int One() => 1; }")
            val error = assertFailsWith<IllegalStateException> { runner.check(project, emptyMap(), 5, false) }
            assertContains(error.message.orEmpty(), "No proof checks found")
            dir.resolve("Other.csproj").writeText(project.readText())
            assertFailsWith<IllegalStateException> { projectFor(dir.resolve("Example.cs"), dir) }
            assertEquals(project, projectFor(project, dir))
        } finally {
            dir.toFile().deleteRecursively()
        }
    }

    @Test fun multipleWidths() {
        val dir = Files.createTempDirectory("rider-targets").toRealPath()
        try {
            val project = dir.resolve("Widths.csproj")
            project.writeText("""<Project Sdk="Microsoft.NET.Sdk">
                <PropertyGroup>
                    <TargetFrameworks>net10.0;netstandard2.1</TargetFrameworks>
                    <LangVersion>latest</LangVersion>
                    <NuGetAudit>false</NuGetAudit>
                    <PlatformTarget Condition="'$(TargetFramework)' == 'net10.0'">x86</PlatformTarget>
                    <PlatformTarget Condition="'$(TargetFramework)' == 'netstandard2.1'">x64</PlatformTarget>
                </PropertyGroup></Project>""")
            dir.resolve("Widths.cs").writeText("""
                using System.Diagnostics.Contracts;
                public static class Widths {
                    public static bool Wide() {
                        Contract.Ensures(Contract.Result<bool>());
                        return System.IntPtr.Size == 8 | System.UIntPtr.Size == 8;
                    }
                }
            """.trimIndent())
            val report = runner.check(project, emptyMap(), 5, true)
            assertEquals(2, report.checks.size, report.output.toString())
            assertEquals(Verdict.FAILED, report.checks.single { "net10.0 · 32-bit" in it.detail }.verdict)
            assertEquals(Verdict.PROVED, report.checks.single { "netstandard2.1 · 64-bit" in it.detail }.verdict)
            assertFalse(Coverage.FULL in report.coverage.values)
        } finally {
            dir.toFile().deleteRecursively()
        }
    }

    @Test fun realCSharp() = example("cs", """
        using System.Diagnostics.Contracts;
        public static class Counter {
            public static int Next(int n) {
                Contract.Requires(n >= 0);
                Contract.Ensures(Contract.Result<int>() > n);
                return n + 1;
            }
        }
    """.trimIndent(), "n >= 0", "n >= 0 && n < int.MaxValue")

    @Test fun realFSharp() = example("fs", """
        module Counter
        open System.Diagnostics.Contracts
        let next (n: int) =
            Contract.Requires(n >= 0)
            Contract.Ensures(Contract.Result<int>() > n)
            n + 1
    """.trimIndent(), "n >= 0", "n >= 0 && n < System.Int32.MaxValue")

    private fun example(ext: String, broken: String, old: String, new: String) {
        val dir = Files.createTempDirectory("rider proof ").toRealPath()
        try {
            val source = dir.resolve("Counter.$ext")
            val project = dir.resolve("Counter.${ext}proj")
            source.writeText(broken)
            project.writeText("""<Project Sdk="Microsoft.NET.Sdk">
                <PropertyGroup><TargetFramework>net10.0</TargetFramework>
                <NuGetAudit>false</NuGetAudit><EnableDefaultCompileItems>false</EnableDefaultCompileItems></PropertyGroup>
                <ItemGroup><Compile Include="${source.fileName}" /></ItemGroup></Project>""")
            assertEquals(project, projectFor(source, dir))
            val bad = runner.check(project, emptyMap(), 5, true)
            assertEquals(Verdict.FAILED, bad.checks.single().verdict, bad.output.toString())
            assertEquals(Location(source, 4), bad.issues.single().at)
            assertTrue(bad.issues.single().input.orEmpty().contains("2147483647"))
            val good = runner.check(project, mapOf(source to broken.replace(old, new)), 5, true)
            assertEquals(Verdict.PROVED, good.checks.single().verdict, good.output.toString())
            assertEquals(source, good.checks.single().at?.file)
            assertTrue(good.issues.isEmpty())
            assertTrue(good.coverage.values.contains(Coverage.FULL))
            assertEquals(broken, source.readText())
            assertEquals(setOf(project, source), dir.listDirectoryEntries().toSet())
        } finally {
            dir.toFile().deleteRecursively()
        }
    }
}
