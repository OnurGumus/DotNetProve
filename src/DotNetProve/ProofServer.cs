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
            ServerInfo = new() { Name = "dotnet-prove", Version = typeof(ProofServer).Assembly.GetName().Version.ToString() },
            ServerInstructions = "Build trusted projects only. Check each status, not just expectationsMet. " +
                "Skipped, unknown and missing checks are unresolved. Never exclude a counterexample just to pass.",
            ToolCollection = [McpServerTool.Create(tools.Temporary), McpServerTool.Create(tools.Project)]
        };
        await using var server = McpServer.Create(new StdioServerTransport(options), options);
        await server.RunAsync();
        return 0;
    }

    [McpServerTool(Name = "prove_temporary")]
    [Description("Check a throwaway C# or F# spec against a trusted project's public API. Builds Release from disk, returns proof results and counterexamples, then deletes the temporary project. Does not replay code.")]
    public Task<CallToolResult> Temporary(
        [Description("Path to a trusted .csproj or .fsproj under the server root.")] string project,
        [Description("Complete source file. Prove annotations are supplied. Example: static class Checks { [Prove] static bool Safe(int x) => Counter.Next(x) > x; } or module Checks\n[<Prove>]\nlet safe (x:int) = Counter.next x > x")] string spec,
        [Description("csharp or fsharp. Defaults to the target project's language.")] string language = null,
        [Description("Framework of the temporary project (default net10.0).")] string framework = "net10.0",
        CancellationToken cancellationToken = default)
        => Check(project, null, spec ?? "", language, framework, cancellationToken);

    [McpServerTool(Name = "prove_project")]
    [Description("Build a trusted project in Release and verify its existing specs and contracts, optionally selecting a method and its dependencies. Reads files on disk.")]
    public Task<CallToolResult> Project(
        [Description("Path to a trusted .csproj or .fsproj under the server root.")] string project,
        [Description("Optional exact case-sensitive method name. All overloads with this name are checked.")] string method = null,
        [Description("Select a target framework for a multi-targeted project.")] string framework = null,
        CancellationToken cancellationToken = default)
        => Check(project, method, null, null, framework, cancellationToken);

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

    static string WriteSpec(string dir, string project, string spec, string language, string framework)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(spec);
        string ext = language switch
        {
            "csharp" => ".cs", "fsharp" => ".fs", null => Path.GetExtension(project)[..3],
            _ => throw new ArgumentException("language must be csharp or fsharp.")
        };
        // Keep user source out of the MSBuild document. Escape MSBuild
        // metacharacters in Include separately from XML escaping.
        string reference = Regex.Replace(project, @"[%$@();'*?]", m => $"%{(int)m.Value[0]:X2}");
        string markers = "Prove" + ext, source = "Checks" + ext;
        using (var input = typeof(ProofServer).Assembly.GetManifestResourceStream(markers))
        using (var output = File.Create(Path.Combine(dir, markers)))
            input.CopyTo(output);
        File.WriteAllText(Path.Combine(dir, source), spec);
        string file = Path.Combine(dir, "TemporaryChecks" + ext + "proj");
        new XElement("Project", new XAttribute("Sdk", "Microsoft.NET.Sdk"),
            new XElement("PropertyGroup",
                new XElement("TargetFramework", framework ?? "net10.0"),
                // The bundled C# annotations use primary constructors even on older target frameworks.
                ext == ".cs" ? new XElement("LangVersion", "latestMajor") : null,
                new XElement("EnableDefaultCompileItems", false),
                new XElement("DefineConstants", "$(DefineConstants);CONTRACTS_FULL")),
            new XElement("ItemGroup",
                new XElement("Compile", new XAttribute("Include", markers)),
                new XElement("Compile", new XAttribute("Include", source)),
                new XElement("ProjectReference", new XAttribute("Include", reference)))).Save(file);
        return file;
    }

    async Task<CallToolResult> Check(string project, string method, string spec, string language, string framework, CancellationToken token)
    {
        using var deadline = CancellationTokenSource.CreateLinkedTokenSource(token);
        deadline.CancelAfter(TimeSpan.FromMinutes(2));
        try
        {
            string target = ResolveProject(project);
            if (framework != null && !Regex.IsMatch(framework, @"\Anet[a-zA-Z0-9.\-]+\z"))
                throw new ArgumentException("Expected a .NET target framework such as net10.0.");
            if (method != null) ArgumentException.ThrowIfNullOrWhiteSpace(method);
            var dir = Directory.CreateTempSubdirectory("dotnet-prove-");
            try
            {
                string work = dir.FullName;
                string file = spec == null ? target : WriteSpec(work, target, spec, language, framework);
                string targetFile = Path.Combine(work, "target.txt");
                // The prover reads package implementations beside the DLL, including for class libraries.
                var build = new ProcessStartInfo("dotnet", ["build", file, "-c", "Release", "-v:q", "--nologo", "--disable-build-servers",
                    "-p:CopyLocalLockFileAssemblies=true",
                    "--artifacts-path", Path.Combine(work, "artifacts"), "-t:Build", "-getProperty:TargetPath",
                    "-getResultOutputFile:" + targetFile]) { WorkingDirectory = Path.GetDirectoryName(target) };
                if (spec == null && framework != null)
                    build.ArgumentList.Add("-p:TargetFramework=" + framework);
                var built = await Run(build, deadline.Token);
                if (built.ExitCode != 0)
                    return Error("Build failed.\n" + built.Output + built.Errors);
                string dll = File.ReadAllText(targetFile).Trim();
                if (!File.Exists(dll))
                    return Error("Build produced no TargetPath. For a multi-targeted project specify framework.");

                var prove = new ProcessStartInfo(Environment.ProcessPath) { WorkingDirectory = work };
                if (Path.GetFileNameWithoutExtension(prove.FileName).Equals("dotnet", StringComparison.OrdinalIgnoreCase))
                    prove.ArgumentList.Add(typeof(ProofServer).Assembly.Location);
                foreach (string arg in new[] { dll, "--report", "json", "--timeout", "15" })
                    prove.ArgumentList.Add(arg);
                if (method != null)
                {
                    prove.ArgumentList.Add("--only");
                    prove.ArgumentList.Add(method);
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
        using var process = Process.Start(start);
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
