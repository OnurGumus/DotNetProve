#if !PROVE_ENGINE_ONLY
using System.Diagnostics;
using System.Text.Json;
using System.Text.RegularExpressions;

// The package contains just the sources. Build a single lesson in isolation so
// unrelated F# proofs and the caller's working tree cannot affect the results.
static class LessonRunner
{
    public const string Usage = "dotnet prove example <project> [--mistake] | dotnet prove example --list";

    sealed record Edit(string Before, string After);
    sealed record Witness(string Call, string Original, string Changed, string Setup = "var s = new Solution();");
    sealed record Lesson(string[] Proofs, Edit Csharp, Edit? Fsharp, string[]? Refute, Witness? Witness);

    static string Read(string file)
    {
        using var reader = new StreamReader(typeof(LessonRunner).Assembly.GetManifestResourceStream(file)
            ?? throw new InvalidDataException($"Missing bundled example file {file}"));
        return reader.ReadToEnd().ReplaceLineEndings("\n");
    }

    public static int Run(string[] args)
    {
        if (args is ["--help" or "-h"])
        {
            Console.WriteLine(Usage);
            Console.WriteLine("Run C# and F# tests and proofs at 32 and 64 bits. Use --mistake to check a deliberate edit in temporary copies.");
            return 0;
        }
        try
        {
            var lessons = JsonSerializer.Deserialize<Dictionary<string, Lesson>>(Read("lessons.json"), JsonSerializerOptions.Web)!;
            if (args is ["--list"])
            {
                foreach (string project in lessons.Keys.Order(StringComparer.Ordinal)) Console.WriteLine(project);
                return 0;
            }
            if (args is not ([_] or [_, "--mistake"]) || !lessons.TryGetValue(args[0], out var lesson))
            {
                Console.Error.WriteLine($"Usage: {Usage}");
                return 2;
            }
            var work = Directory.CreateTempSubdirectory("dotnet-prove-example-");
            try
            {
                RunLesson(work.FullName, args[0], lesson, args.Length == 2);
                return 0;
            }
            finally { work.Delete(recursive: true); }
        }
        catch (Exception ex) when (ex is IOException or InvalidDataException or UnauthorizedAccessException
            or System.ComponentModel.Win32Exception or JsonException or TimeoutException)
        {
            Console.Error.WriteLine($"example: {ex.Message}");
            return 1;
        }
    }

    // Release and Proof must compile the same solution. Keep conditional
    // compilation and proof annotations in the separate proof files.
    static void CheckSolution(string name, string file, string text)
    {
        using var lines = new StringReader(text);
        for (int line = 1; lines.ReadLine() is { } source; line++)
        {
            string code = source.Split("//", 2)[0];
            if (Regex.IsMatch(code, @"^\s*#\s*(if|elif|else|endif|define|undef)\b|\b(Prove|LoopProof|PROOF|CONTRACTS_FULL|Contract)\b"))
                throw new InvalidDataException($"{name}/{file}:{line}: keep proof code and conditional compilation out of the solution.");
        }
    }

    static void RunLesson(string root, string name, Lesson lesson, bool mistake)
    {
        string Source(string file) => Read($"{name}.{file}");
        string folder = Path.Combine(root, "examples", "algorithms");
        string cs = Path.Combine(folder, name);
        string fs = Path.Combine(folder, "FSharp");
        string runtime = Path.Combine(fs, "Runtime");
        string annotations = Path.Combine(root, "annotations");
        Directory.CreateDirectory(annotations);
        Directory.CreateDirectory(cs);
        Directory.CreateDirectory(runtime);
        foreach (string file in new[] { "Prove.cs", "Prove.fs" })
            File.WriteAllText(Path.Combine(annotations, file), Read(file));
        foreach (string file in new[] { "Directory.Build.props", "NuGet.Config" })
            File.WriteAllText(Path.Combine(folder, file), Read(file));
        File.WriteAllText(Path.Combine(fs, "LeetCode.fsproj"), Read("LeetCode.fsproj"));
        File.WriteAllText(Path.Combine(runtime, "Runtime.csproj"), Read("Runtime.csproj"));
        foreach (string file in new[] { $"{name}.csproj", "Program.cs", "Proof.cs", "Proof.fs" })
            File.WriteAllText(Path.Combine(cs, file), Source(file));

        void Solutions(bool changed)
        {
            void Write(string lang, string file, Edit edit)
            {
                string text = Source(file);
                CheckSolution(name, file, text);
                if (changed)
                {
                    int index = text.IndexOf(edit.Before, StringComparison.Ordinal);
                    if (index < 0 || index != text.LastIndexOf(edit.Before, StringComparison.Ordinal))
                        throw new InvalidDataException($"Expected exactly one edit in {name}/{file}.");
                    Console.WriteLine($"{name} ({lang})\n- {edit.Before}\n+ {edit.After}");
                    text = text.Replace(edit.Before, edit.After, StringComparison.Ordinal);
                    CheckSolution(name, file, text);
                }
                File.WriteAllText(Path.Combine(cs, file), text);
            }
            Write("C#", name == "Trie" ? "Trie.cs" : "Solution.cs", lesson.Csharp);
            Write("F#", "Solution.fs", lesson.Fsharp ?? lesson.Csharp);
        }

        void Test(string label)
        {
            foreach (var (language, project, assembly) in new[] { ("C#", cs, name), ("F#", runtime, name + "Tests") })
            {
                Console.WriteLine($"{name} ({language}) — {label}");
                Build(project, "Release", $"-p:Example={name}");
                Dotnet(project, AssemblyPath(project, "Release", assembly));
            }
        }

        if (mistake && lesson.Witness is { } w)
        {
            foreach (bool changed in new[] { false, true })
            {
                Solutions(changed);
                // Compare typed answers so equivalent literals (8 and 8L,
                // for example) cannot pass as a changed answer.
                File.WriteAllText(Path.Combine(cs, "Program.cs"), $$"""
                    {{w.Setup}}
                    var actual = {{w.Call}};
                    var edited = {{(changed ? "true" : "false")}};
                    var original = {{w.Original}};
                    var expected = {{(changed ? w.Changed : "original")}};
                    Console.WriteLine($"Returned '{actual}' at runtime");
                    if (edited && actual == original)
                    {
                        Console.Error.WriteLine("The edit left the answer unchanged.");
                        return 1;
                    }
                    if (actual != expected)
                    {
                        Console.Error.WriteLine($"Expected '{expected}'");
                        return 1;
                    }
                    return 0;
                    """);
                Test(changed ? "edited runtime example" : "original runtime example");
            }
            return;
        }

        Solutions(mistake);
        if (!mistake) Test("runtime tests");
        foreach (var (language, project, assembly, prefix) in new[]
                 { ("C#", cs, name, "Proof::"), ("F#", fs, "LeetCode", $"LeetCode.{name}.Proof::") })
        {
            Console.WriteLine($"{name} ({language}) — {(mistake ? "checking the mistake" : "checking proofs")}");
            Build(project, "Proof");
            string dll = AssemblyPath(project, "Proof", assembly);
            if (mistake)
            {
                if (lesson.Refute is not { Length: > 0 }) throw new InvalidDataException($"Missing exercise for {name}");
                foreach (string method in lesson.Refute)
                    Verify(project, dll, name, prefix, [method], true);
            }
            else Verify(project, dll, name, prefix, lesson.Proofs, false);
        }
    }

    static string AssemblyPath(string project, string config, string assembly) =>
        Path.Combine(project, "bin", config, "net10.0", assembly + ".dll");

    static void Build(string project, string config, params string[] options) =>
        Dotnet(project, ["build", "-c", config, "--nologo", "-v:q", "-noAutoResponse",
            "-p:ImportDirectoryBuildTargets=false", "-p:ImportDirectoryPackagesProps=false", .. options]);

    sealed record Check(string Method, string Signature, int Width, string Status, bool ExpectedFailure,
                        JsonElement[] Diagnostics, string[] Dependencies, string Message);
    sealed record Report(Check[] Checks, string? Error);

    static void Verify(string project, string dll, string name, string prefix, string[] methods, bool mistake)
    {
        string[] filter = mistake ? ["--only", methods.Single()] : [];
        var (exit, json) = RunDotnet(project, [typeof(LessonRunner).Assembly.Location, dll,
            "--widths", "32,64", "--report", "json", .. filter]);
        if (string.IsNullOrWhiteSpace(json)) throw new InvalidDataException($"{name} produced no proof report.");
        var report = JsonSerializer.Deserialize<Report>(json, JsonSerializerOptions.Web)!;
        string status = mistake ? "refuted" : "proved";
        var expected = (from method in methods from width in new[] { 32, 64 } select (method, width)).ToHashSet();
        if (!string.IsNullOrEmpty(report.Error)) throw new InvalidDataException(report.Error);
        // Contracted helpers (for example Dota2Senate.Slide) are also checked.
        // Require their own verdicts without counting them as named [Prove] roots.
        var seen = new HashSet<(string, int)>();
        foreach (var check in report.Checks)
        {
            if (check.Status != status || check.ExpectedFailure || check.Diagnostics.Length != 0)
                throw new InvalidDataException($"{name} expected {status} for {check.Signature} at {check.Width} bits. {check.Message} {string.Join(" ", check.Diagnostics)}");
            if (!seen.Add((check.Signature, check.Width)) || check.Width is not (32 or 64))
                throw new InvalidDataException($"Unexpected check for {check.Signature} at {check.Width} bits.");
            if (mistake || methods.Contains(check.Method))
            {
                if (!check.Signature.StartsWith(prefix + check.Method + "(", StringComparison.Ordinal) ||
                    !expected.Remove((check.Method, check.Width)))
                    throw new InvalidDataException($"Unexpected proof {check.Signature} at {check.Width} bits.");
            }
            if (mistake) Console.WriteLine($"{check.Method} at {check.Width} bits — {check.Message}");
        }
        if (!mistake)
            foreach (var check in report.Checks)
                foreach (string dependency in check.Dependencies)
                    if (dependency.StartsWith(prefix, StringComparison.Ordinal) && !seen.Contains((dependency, check.Width)))
                        throw new InvalidDataException($"Missing dependency {dependency} at {check.Width} bits.");
        if (exit != (mistake ? 1 : 0) || methods.Length == 0 || expected.Count != 0)
            throw new InvalidDataException($"{name} proof run exited {exit}. Missing checks: {string.Join(", ", expected)}");
        Console.WriteLine($"{name} {status} at 32, 64 bits — {string.Join(", ", methods)}");
    }

    static void Dotnet(string project, params string[] args)
    {
        // Stop a nonterminating exercise. Proofs use the prover's per-query
        // timeout instead, since a single lesson can issue many queries.
        var (exit, output) = RunDotnet(project, args, args[0] == "build" ? Timeout.Infinite : 60_000);
        if (exit != 0) throw new InvalidDataException($"dotnet {args[0]} exited {exit}.\n{output}");
        if (args[0] != "build") Console.Write(output);
    }

    static (int Exit, string Output) RunDotnet(string project, string[] args, int timeout = Timeout.Infinite)
    {
        var start = new ProcessStartInfo("dotnet") { WorkingDirectory = project, RedirectStandardOutput = true, UseShellExecute = false };
        foreach (string arg in args) start.ArgumentList.Add(arg);
        start.Environment.Remove("PROVE_ONLY");
        if (Environment.GetEnvironmentVariable("Z3") is { Length: > 0 } z3 && File.Exists(z3))
            start.Environment["Z3"] = Path.GetFullPath(z3);
        using var process = Process.Start(start) ?? throw new IOException("Could not start dotnet.");
        var output = process.StandardOutput.ReadToEndAsync();
        if (!process.WaitForExit(timeout))
        {
            process.Kill(entireProcessTree: true);
            throw new TimeoutException($"Timed out running dotnet {args[0]}.");
        }
        return (process.ExitCode, output.GetAwaiter().GetResult());
    }
}
#endif
