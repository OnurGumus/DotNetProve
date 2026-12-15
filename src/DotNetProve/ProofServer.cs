using System.ComponentModel;
using System.Diagnostics;
using System.Text.Json;
using System.Text.RegularExpressions;
using System.Xml.Linq;
using ModelContextProtocol.Protocol;
using ModelContextProtocol.Server;

// The MCP host owns the protocol streams. Builds and proof runs get their own
// processes, so a cancelled solver or a bad assembly can't poison later calls.
sealed class ProofServer(string root)
{
    public static async Task<int> RunAsync(string[] args)
    {
        if (args is not ([] or ["--root", _]))
        {
            Console.Error.WriteLine("usage: dotnet prove mcp [--root <trusted-directory>]");
            return 2;
        }
        string directory = args.Length == 0 ? Environment.CurrentDirectory : args[1];
        if (!Directory.Exists(directory))
        {
            Console.Error.WriteLine($"No directory {directory}");
            return 2;
        }
        var tools = new ProofServer(Path.GetFullPath(directory));
        var options = new McpServerOptions
        {
            ServerInfo = new() { Name = "dotnet-prove", Version = typeof(ProofServer).Assembly.GetName().Version!.ToString() },
            ServerInstructions = "Build trusted projects only. For races and deadlocks use prove_project or prove_temporary " +
                "with a synchronous Boolean [ConcurrentProve] spec. Call Prove.Concurrent or Prove.ConcurrentAsync once with 2-4 delegates " +
                "sharing the intended state. Check results and final fields. Report checks[].concurrency, problems[].schedule inputs " +
                "and ordered steps, plus the message for deadlock owners. Proofs assume sequential consistency. " +
                "Check each status and width, even when expectationsMet is true. " +
                "Skipped, unknown and missing checks are unresolved. Never exclude a counterexample just to pass.",
            ToolCollection = [McpServerTool.Create(tools.Temporary), McpServerTool.Create(tools.Project)]
        };
        await using var server = McpServer.Create(new StdioServerTransport(options), options);
        await server.RunAsync();
        return 0;
    }

    [McpServerTool(Name = "prove_temporary")]
    [Description("Check a throwaway C# or F# spec against a trusted project's public API. Use [ConcurrentProve] on a synchronous Boolean spec with Prove.Concurrent or Prove.ConcurrentAsync (Task.Yield, completed tasks). " +
        "Builds Release from disk, returns proof results and counterexamples, then deletes the temporary project. Does not replay code.")]
    public Task<CallToolResult> Temporary(
        [Description("Path to a trusted .csproj or .fsproj under the server root.")] string project,
        [Description("Complete source file. Prove annotations are supplied. Example: static class Checks { [Prove] static bool Safe(int x) => Counter.Next(x) > x; } or module Checks\n[<Prove>]\nlet safe (x:int) = Counter.next x > x")] string spec,
        [Description("csharp or fsharp. Defaults to the target project's language.")] string? language = null,
        [Description("Select a target framework for a multi-targeted project. The spec uses the same framework.")] string? framework = null,
        [Description("Native integer widths, e.g. [32,64]. Defaults to the host width.")] int[]? widths = null,
        CancellationToken cancellationToken = default)
        => Check(project, null, spec ?? "", language, framework, widths, cancellationToken);

    [McpServerTool(Name = "prove_project")]
    [Description("Build a trusted project in Release and verify existing specs and contracts, optionally selecting a method and its dependencies. " +
        "For [ConcurrentProve] races and deadlocks with Prove.Concurrent or Prove.ConcurrentAsync select the spec method. Reads files on disk.")]
    public Task<CallToolResult> Project(
        [Description("Path to a trusted .csproj or .fsproj under the server root.")] string project,
        [Description("Optional exact case-sensitive method name. All overloads with this name are checked.")] string? method = null,
        [Description("Select a target framework for a multi-targeted project.")] string? framework = null,
        [Description("Native integer widths, e.g. [32,64]. Defaults to the host width.")] int[]? widths = null,
        CancellationToken cancellationToken = default)
        => Check(project, method, null, null, framework, widths, cancellationToken);

    string ResolveProject(string project)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(project);
        string path = Path.GetFullPath(project, root);
        string relative = Path.GetRelativePath(root, path);
        if (Path.IsPathRooted(relative) || relative.Split(Path.DirectorySeparatorChar)[0] == ".."
            || Path.GetExtension(path) is not (".csproj" or ".fsproj"))
            throw new ArgumentException("Expected a .csproj or .fsproj inside the server root.");
        string current = root;
        foreach (var segment in relative.Split(Path.DirectorySeparatorChar))
        {
            current = Path.Combine(current, segment);
            if (File.GetAttributes(current).HasFlag(FileAttributes.ReparsePoint))
                throw new ArgumentException("Project paths through symbolic links are not supported.");
        }
        return path;
    }

    static string WriteSpec(string dir, string dll, string spec, string ext, string framework)
    {
        // Reference the target's resolved assemblies. A ProjectReference would
        // restore its packages again, outside the target's NuGet settings.
        var references = Directory.EnumerateFiles(Path.GetDirectoryName(dll)!, "*.dll")
            .Where(path => (ext != ".fs" || Path.GetFileName(path) != "FSharp.Core.dll") && Cli.HasIL(path))
            .Select(path => new XElement("Reference", new XAttribute("Include",
                Regex.Replace(path, @"[%$@();'*?]", m => $"%{(int)m.Value[0]:X2}"))));
        string markers = "Prove" + ext, source = "Checks" + ext;
        using (var input = typeof(ProofServer).Assembly.GetManifestResourceStream(markers)!)
        using (var output = File.Create(Path.Combine(dir, markers)))
            input.CopyTo(output);
        File.WriteAllText(Path.Combine(dir, source), spec);
        string file = Path.Combine(dir, $"TemporaryChecks_{Guid.NewGuid():N}{ext}proj");
        new XElement("Project", new XAttribute("Sdk", "Microsoft.NET.Sdk"),
            new XElement("PropertyGroup",
                new XElement("TargetFramework", framework),
                // The bundled C# annotations use primary constructors even on older target frameworks.
                ext == ".cs" ? new XElement("LangVersion", "latestMajor") : null,
                new XElement("EnableDefaultCompileItems", false),
                new XElement("DefineConstants", "$(DefineConstants);CONTRACTS_FULL")),
            new XElement("ItemGroup",
                new XElement("Compile", new XAttribute("Include", markers)),
                new XElement("Compile", new XAttribute("Include", source)),
                references)).Save(file);
        return file;
    }

    static async Task<(string Dll, string Framework)> Build(string file, string? framework, string work,
        string workingDirectory, CancellationToken token)
    {
        string targetFile = Path.Combine(work, Path.GetFileName(file) + ".json");
        // The prover reads package implementations beside the DLL, including for class libraries.
        var build = new ProcessStartInfo("dotnet", ["build", file, "-c", "Release", "-v:q", "--nologo",
            "--disable-build-servers", "-p:CopyLocalLockFileAssemblies=true",
            "--artifacts-path", Path.Combine(work, "artifacts"), "-t:Build",
            "-getProperty:TargetPath,TargetFramework", "-getResultOutputFile:" + targetFile])
        {
            WorkingDirectory = workingDirectory
        };
        if (framework != null)
        {
            build.ArgumentList.Add("--framework");
            build.ArgumentList.Add(framework);
        }
        var built = await Run(build, token);
        if (built.ExitCode != 0)
            throw new IOException("Build failed.\n" + built.Output + built.Errors);
        var properties = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(targetFile)).GetProperty("Properties");
        string? dll = properties.GetProperty("TargetPath").GetString();
        if (!File.Exists(dll))
            throw new IOException("Build produced no TargetPath. For a multi-targeted project specify framework.");
        return (dll, properties.GetProperty("TargetFramework").GetString()!);
    }

    async Task<CallToolResult> Check(string project, string? method, string? spec, string? language, string? framework, int[]? widths, CancellationToken token)
    {
        using var deadline = CancellationTokenSource.CreateLinkedTokenSource(token);
        deadline.CancelAfter(TimeSpan.FromMinutes(2));
        try
        {
            string target = ResolveProject(project);
            if (framework != null && !Regex.IsMatch(framework, @"\Anet[a-zA-Z0-9.\-]+\z"))
                throw new ArgumentException("Expected a .NET target framework such as net10.0.");
            if (method != null) ArgumentException.ThrowIfNullOrWhiteSpace(method);
            if (spec != null) ArgumentException.ThrowIfNullOrWhiteSpace(spec);
            if (widths != null && (widths.Length == 0 || widths.Any(w => w is not (16 or 32 or 64))))
                throw new ArgumentException("Choose native integer widths from 16, 32 and 64.");
            string ext = language switch
            {
                "csharp" => ".cs", "fsharp" => ".fs", null => Path.GetExtension(target)[..3],
                _ => throw new ArgumentException("language must be csharp or fsharp.")
            };
            var dir = Directory.CreateTempSubdirectory("dotnet-prove-");
            try
            {
                string work = dir.FullName;
                string cwd = Path.GetDirectoryName(target)!;
                var (dll, tfm) = await Build(target, framework, work, cwd, deadline.Token);
                if (spec != null)
                {
                    string file = WriteSpec(work, dll, spec, ext, tfm);
                    (dll, _) = await Build(file, null, work, cwd, deadline.Token);
                }

                var prove = new ProcessStartInfo(Environment.ProcessPath!) { WorkingDirectory = work };
                if (Path.GetFileNameWithoutExtension(prove.FileName).Equals("dotnet", StringComparison.OrdinalIgnoreCase))
                    prove.ArgumentList.Add(typeof(ProofServer).Assembly.Location);
                foreach (string arg in new[] { dll, "--report", "json", "--timeout", "15" })
                    prove.ArgumentList.Add(arg);
                if (method != null)
                {
                    prove.ArgumentList.Add("--only");
                    prove.ArgumentList.Add(method);
                }
                if (widths != null)
                {
                    prove.ArgumentList.Add("--widths");
                    prove.ArgumentList.Add(string.Join(",", widths.Distinct()));
                }
                foreach (string key in new[] { "PROVE_ONLY", "PROVE_KEEP", "PROVE_REPORT", "PROVE_WIDTHS",
                    "DOTNETPROVE_CACHE_FILE", "DOTNETPROVE_SMALL_INPUTS" })
                    prove.Environment.Remove(key);
                // Solver scratch files also disappear on cancellation.
                foreach (string key in new[] { "TMP", "TEMP", "TMPDIR" })
                    prove.Environment[key] = work;
                var result = await Run(prove, deadline.Token);
                if (result.ExitCode is not (0 or 1) || string.IsNullOrWhiteSpace(result.Output))
                    return Error("Prover failed.\n" + result.Errors);
                var report = JsonSerializer.Deserialize<JsonElement>(result.Output);
                var content = new List<ContentBlock> { new TextContentBlock { Text = result.Output.Trim() } };
                if (!string.IsNullOrWhiteSpace(result.Errors))
                    content.Add(new TextContentBlock { Text = result.Errors.Trim() });
                return new CallToolResult { StructuredContent = report, Content = content };
            }
            finally
            {
                dir.Delete(recursive: true);
            }
        }
        catch (OperationCanceledException) when (!token.IsCancellationRequested)
        {
            return Error("The two-minute build and proof deadline expired. The result is unresolved.");
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException or ArgumentException or Win32Exception or JsonException)
        {
            return Error(ex.Message);
        }
    }

    static CallToolResult Error(string message) => new()
    {
        IsError = true, Content = [new TextContentBlock { Text = message }]
    };

    static async Task<(int ExitCode, string Output, string Errors)> Run(ProcessStartInfo start, CancellationToken token)
    {
        token.ThrowIfCancellationRequested();
        start.RedirectStandardInput = start.RedirectStandardOutput = start.RedirectStandardError = true;
        using var process = Process.Start(start)!;
        process.StandardInput.Close();
        var output = process.StandardOutput.ReadToEndAsync(token);
        var errors = process.StandardError.ReadToEndAsync(token);
        try
        {
            await process.WaitForExitAsync(token);
            return (process.ExitCode, await output, await errors);
        }
        catch (OperationCanceledException)
        {
            if (!process.HasExited) process.Kill(entireProcessTree: true);
            await process.WaitForExitAsync();
            throw;
        }
    }
}
