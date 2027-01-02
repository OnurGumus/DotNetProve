using System.ComponentModel;
using System.Diagnostics;
using System.Text.Json;
using System.Text.Json.Nodes;
using System.Text.RegularExpressions;
using System.Xml.Linq;
using ModelContextProtocol.Protocol;
using ModelContextProtocol.Server;

// The MCP host owns the protocol streams. Builds and proof runs get their own
// processes, so a cancelled solver or a bad assembly can't poison later calls.
sealed class ProofServer(string root)
{
    const string OpaqueChecks =
        "For a pure, total static helper over string, bool, char, integer and enum values, use [OpaqueDeterministic] with NoInlining on the helper, " +
        "or name it with opaque or [OpaqueDeterministic(\"Module::function\")] on the spec. " +
        "Report conditional results and checks[].opaqueAssumptions, including for counterexamples. " +
        "On a deadline inspect partial, checks, running and pendingDependencies. Missing results are unresolved. ";

    const string BuildProperties =
        "Optional MSBuild properties as string pairs, e.g. {\"ProofBuild\":\"true\"}, for conditional contracts and spec files. " +
        "Inspect buildWarnings for missing CONTRACTS_FULL in the selected build.";

    const string ContractChecks =
        "For outside calls, mark a static witness (receiver first for instance targets, awaited result for tasks) [AssumeContract(\"Type::Method\")] including any namespace and state its Requires and Ensures. " +
        "A second argument names the spec where the witness overrides the default, including through helpers. " +
        "For a method with Ensures, put Prove.UseContract(nameof(Model)) after the clauses and [ContractModel(\"Type::Method\")] on the static witness. " +
        "For sequential calls that share state, use [StatefulModel(\"Type::Method\", nameof(Spec))] with Prove.ModelRead and Prove.ModelWrite. " +
        "For a directly awaited task, throw a supported parameterless exception in the model to check retry or cancellation handling. " +
        "In a sequential spec, use Prove.Setup(Prove.Call(\"Audio::Finish\", id).Returns(id + 1)) for a repeated response or Prove.SetupSequence for exact ordered responses, including .Throws<TimeoutException>(). " +
        "For bounded async retries, configure responses before the loop. A tracked task path exceeding 32 backward branches remains unresolved. " +
        "Use disjoint Setup rules for different arguments to the same target. Each call must match exactly one rule and each rule must be reachable. " +
        "Compute each result from the actual arguments with .Returns((int id) => id + 1) or F# .Returns<int, int>(fun id -> id + 1). A single type in .Returns<int>(r => r > 0) constrains the result. " +
        "Use Prove.Any<int>(), Prove.Between(low, high) or Prove.Matching<int>(x => x > 0) in call patterns. Report the callSetup assumption. " +
        "To throw on selected inputs, chain .ThrowsWhen<ArgumentException>(id => id < 0) before .Returns(...). Both outcomes consume one sequence step. " +
        "Check call counts and order directly in the proof with Prove.CalledExactly, CalledExactlyOnce, CalledBefore and NeverCalled. " +
        "Use Prove.CalledInSequence with literal target names for the exact order of calls so far to those targets, including repetitions. " +
        "Inside that sequence, replace a name with Prove.Call(\"Audio::Send\", id, 0) to match the arguments at that position. " +
        "CalledWith, AlwaysCalledWith and NeverCalledWith match one to four int or bool arguments of the same invocation. AlwaysCalledWith requires a call. " +
        "Calls must meet the Requires. Their proofs are conditional, and checks[].assumptions lists each trustedContract. The real method is never checked. ";

    const string AssumeChecks =
        "An Assume in the body of a Boolean spec states its inputs. An Assume in a helper or after a contract block is trusted unless the prover establishes it, " +
        "so the proof is conditional. Report checks[].assumptions, including F# helpers' copies marked inlined. ";

    const string ExceptionChecks =
        "NoThrow forbids modeled exceptions from escaping. Throws allows normal returns or the listed exact types. " +
        "MustThrow requires the exact type on every allowed input. ";

    const string OwnershipChecks =
        "For experimental ownership checks mark callers with [CheckOwnership]. [Owned] moves an input or receives a move into an instance field and [return: Owned] hands ownership back. " +
        "[BorrowedMut] lends exclusive write access for the call. [Borrowed] lends read access. " +
        "[return: BorrowedFrom(nameof(data))] ties a shared result to an input or its child. " +
        "[return: BorrowedMutFrom(nameof(box))] lends a mutable input or its owned field until the root is reused. " +
        "For partial moves use Interlocked.Exchange(ref box.Data, null) on an independent [Owned] field. " +
        "Refill it on every path before passing the whole object. " +
        "Use AsSpan(start, count) on primitive arrays with disjoint literal ranges. Reference array stores move the item and reads borrow it shared. " +
        "For List<T> or F# ResizeArray<T>, structural edits end CollectionsMarshal.AsSpan views, read-only wrappers and enumerators. Reacquire them after editing. " +
        "Dictionary<TKey,TValue> lookups borrow reference values shared. Use [DefaultComparer] on inputs when justified. Replacement and removal end earlier views. " +
        "HashSet<T>.Add moves mutable items on success. Branch directly on Add or Remove to preserve borrows on failure. Set algebra requires an exact HashSet source. " +
        "Queue<T> and Stack<T> move items on insertion. Peek borrows. Pop and Dequeue can return owners for checked local collections or [OwnedElements] inputs. " +
        "F# list, Map and Set updates can share inputs. Name every possible source with [BorrowedFrom]. " +
        "For a returned array slice use [BorrowedMutFrom] on Span<T> or [BorrowedFrom] on ReadOnlySpan<T>. Check every possible source and any later move. " +
        "Pass [BorrowedMut] Span<T> or [Borrowed] ReadOnlySpan<T> by value. For Slice(start, count), check the original array offset and reuse of the parent span. " +
        "Use each new loop borrow within its iteration. Copy a scalar from a span enumerator before MoveNext instead of retaining a reference to Current. " +
        "Keep F# ownership signatures visible with MethodImplOptions.NoInlining, including those in referenced F# libraries. " +
        "A borrowed result needs a tracked source. Mark the factory of that source [return: Owned]. ";

    const int DefaultBudgetMs = 120000;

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
            ServerInstructions = "Build trusted projects only. Use discover_rules on the transition to find business rules, " +
                "then prove_project on the named spec to verify policy. For [Reachable] inspect the status and witness. " +
                OpaqueChecks +
                "Use suggest_proof_targets for a ranked list of coverage gaps and optional surviving mutations. " +
                "For mapped source lines request lineCoverage on prove_project or prove_temporary. " +
                "For optional mutation testing after proof, use mutate_project on the implementation " +
                "or mutate_contracts on the callee. Check errors and inspect mutations[] or contracts[].callers at each width. " +
                "Survivors can expose weak specs. Preserved caller proofs alone do not justify removing a guarantee. " +
                "For races and deadlocks use prove_project or prove_temporary " +
                "with a synchronous Boolean [ConcurrentProve] spec. Call Prove.Concurrent or Prove.ConcurrentAsync once with 2-4 delegates " +
                "sharing the intended state. Check results and final fields. Report checks[].concurrency, problems[].schedule inputs " +
                "and ordered steps, plus the message for deadlock owners. Proofs assume sequential consistency. " +
                "Use discover_rules for NoThrow or Throws suggestions. Verify with prove_project or prove_temporary. " + ExceptionChecks +
                OwnershipChecks +
                "For rejection, use a separate MustThrow spec restricted to invalid inputs. " +
                "Check the requested method, status and width even when expectationsMet is true. " +
                "Skipped, unknown and missing checks are unresolved. Never exclude a counterexample just to pass.",
            ToolCollection = [McpServerTool.Create(tools.Temporary), McpServerTool.Create(tools.Project),
                McpServerTool.Create(tools.Discover), McpServerTool.Create(tools.MutateProject),
                McpServerTool.Create(tools.MutateContracts), McpServerTool.Create(tools.SuggestTargets)]
        };
        await using var server = McpServer.Create(new StdioServerTransport(options), options);
        await server.RunAsync();
        return 0;
    }

    const string CoverageOption = "Include module coverage, worst method CRAP and lineCoverage.files for the target project. Each file groups one-based lines by proved, partial, failed or unknown. " +
        "evidence[].check indexes checks[] from zero. Adds solver queries. Coverage does not establish runtime reachability or specification strength.";

    [McpServerTool(Name = "prove_temporary")]
    [Description("Check a temporary C# or F# spec against a trusted public API. " + OpaqueChecks + ContractChecks + AssumeChecks + ExceptionChecks + OwnershipChecks +
        "Supports DecisionTable with Prove.Rule. For Aggregate define decide(command, state), fold(event, state), initial() and a state or (before, command, action, after) rule in the same module. For StateMachine define the step, spec and optional [Invariant] state predicates in the same type or module. " +
        "Use [ConcurrentProve] with Prove.Concurrent or Prove.ConcurrentAsync for races and deadlocks. " +
        "Builds Release, returns counterexamples and removes temporary files. No replay.")]
    public Task<CallToolResult> Temporary(
        [Description("Path to a trusted .csproj or .fsproj under the server root.")] string project,
        [Description("Complete source file. Prove annotations are supplied. Example: static class Checks { [Prove] static bool Safe(int x) => Counter.Next(x) > x; } or module Checks\n[<Prove>]\nlet safe (x:int) = Counter.next x > x")] string spec,
        [Description("csharp or fsharp. Defaults to the target project's language.")] string? language = null,
        [Description("Select a target framework for a multi-targeted project. The spec uses the same framework.")] string? framework = null,
        [Description("Native integer widths, e.g. [32,64]. Defaults to the host width.")] int[]? widths = null,
        [Description("Assume these static helpers over string, bool, char, integer and enum values are pure, total and deterministic. Use exact Module::function names, or a full signature such as Module::function(Int32,String)Boolean to select an overload.")] string[]? opaque = null,
        [Description("Objects per type or arrays per element type. Default 4.")] int? objectLimit = null,
        [Description("Total build and proof time in milliseconds. Default 120000.")] int budgetMs = DefaultBudgetMs,
        [Description("Fail any proof that depends on an unverified Assume, trusted contract or opaque helper. Its status stays conditional and expectationMet is false.")] bool requireUnconditional = false,
        [Description("Accept approved assumptions from the project trust policy and fail on any others. JSON status stays conditional.")] bool requireTrusted = false,
        [Description(CoverageOption)] bool lineCoverage = false,
        [Description("Minimum percentage of unconditionally covered lines per module (0 to 100). Enables lineCoverage.")] decimal? minLineCoverage = null,
        [Description("Minimum percentage of conditional branch outcomes covered per module (0 to 100).")] decimal? minBranchCoverage = null,
        [Description("Maximum CRAP score allowed for any measured method. Enables lineCoverage.")] decimal? maxCrap = null,
        CancellationToken cancellationToken = default)
        => Check(project, null, framework, widths, cancellationToken, lineCoverage: lineCoverage, minLineCoverage: minLineCoverage, minBranchCoverage: minBranchCoverage, maxCrap: maxCrap, spec: spec ?? "", language: language,
            opaque: opaque, objectLimit: objectLimit, budgetMs: budgetMs, requireTrusted: requireTrusted, requireUnconditional: requireUnconditional);

    [McpServerTool(Name = "prove_project")]
    [Description("Build a trusted C# or F# project in Release and verify existing specs and contracts. " + OpaqueChecks + ContractChecks + AssumeChecks + ExceptionChecks + OwnershipChecks +
        "Checks DecisionTable coverage and policy, plus Aggregate and StateMachine rules and their [Invariant] predicates over all finite command histories and symbolic user IDs. " +
        "For [ConcurrentProve] with Prove.Concurrent or Prove.ConcurrentAsync select the spec method. Returns counterexamples and dependencies.")]
    public Task<CallToolResult> Project(
        [Description("Path to a trusted .csproj or .fsproj under the server root.")] string project,
        [Description("Optional exact case-sensitive method name. All overloads with this name are checked.")] string? method = null,
        [Description("Select a target framework for a multi-targeted project.")] string? framework = null,
        [Description("Native integer widths, e.g. [32,64]. Defaults to the host width.")] int[]? widths = null,
        [Description("Assume these static helpers over string, bool, char, integer and enum values are pure, total and deterministic. Use exact Module::function names, or a full signature such as Module::function(Int32,String)Boolean to select an overload.")] string[]? opaque = null,
        [Description("Objects per type or arrays per element type. Default 4.")] int? objectLimit = null,
        [Description("Total build and proof time in milliseconds. Default 120000.")] int budgetMs = DefaultBudgetMs,
        [Description("Fail any proof that depends on an unverified Assume, trusted contract or opaque helper. Its status stays conditional and expectationMet is false.")] bool requireUnconditional = false,
        [Description("Accept approved assumptions from the project trust policy and fail on any others. JSON status stays conditional.")] bool requireTrusted = false,
        [Description(BuildProperties)] Dictionary<string, string>? properties = null,
        [Description(CoverageOption)] bool lineCoverage = false,
        [Description("Minimum percentage of unconditionally covered lines per module (0 to 100). Enables lineCoverage.")] decimal? minLineCoverage = null,
        [Description("Minimum percentage of conditional branch outcomes covered per module (0 to 100).")] decimal? minBranchCoverage = null,
        [Description("Maximum CRAP score allowed for any measured method. Enables lineCoverage.")] decimal? maxCrap = null,
        [Description("Also run implementation mutations in this assembly and include mutation scores. Surviving or unresolved mutations fail expectations.")] bool withMutations = false,
        CancellationToken cancellationToken = default)
        => Check(project, method, framework, widths, cancellationToken, lineCoverage: lineCoverage, withMutations: withMutations, minLineCoverage: minLineCoverage, minBranchCoverage: minBranchCoverage, maxCrap: maxCrap,
            opaque: opaque, objectLimit: objectLimit, budgetMs: budgetMs, requireTrusted: requireTrusted, requireUnconditional: requireUnconditional, properties: properties);

    [McpServerTool(Name = "suggest_proof_targets")]
    [Description("Build and check a trusted project. Rank up to ten methods by surviving mutations, uncovered public APIs, CRAP and gaps in branch or line coverage. Returns reasons and source locations. Missing coverage is unresolved. Does not edit source.")]
    public Task<CallToolResult> SuggestTargets(
        [Description("Path to a trusted .csproj or .fsproj under the server root.")] string project,
        [Description("Optional target framework.")] string? framework = null,
        [Description("Native integer widths. Defaults to the host width.")] int[]? widths = null,
        [Description(BuildProperties)] Dictionary<string, string>? properties = null,
        [Description("Run mutation analysis to include surviving and uncovered changes. Adds solver work.")] bool withMutations = false,
        [Description("Total build and proof budget in milliseconds.")] int budgetMs = DefaultBudgetMs,
        CancellationToken cancellationToken = default)
        => Check(project, null, framework, widths, cancellationToken, properties: properties, budgetMs: budgetMs,
            lineCoverage: true, withMutations: withMutations, targetsOnly: true);

    [McpServerTool(Name = "mutate_project")]
    [Description("Check whether contracts or specs detect symbolic changes to a trusted C# or F# implementation. " +
        "Select the implementation method. Specs may call it through helpers in the same assembly. For StateMachine transitions check killedBy and unresolved for each branch. Inspect mutations[] for surviving changes and distinguishing inputs. " +
        "Report trustedContracts and opaqueAssumptions on each conditional row. Run prove_project separately. Does not edit source or assemblies.")]
    public Task<CallToolResult> MutateProject(
        [Description("Path to a trusted .csproj or .fsproj under the server root.")] string project,
        [Description("Exact implementation name or signature, e.g. eligible. Omit to scan all supported methods.")] string? method = null,
        [Description("Select a target framework for a multi-targeted project.")] string? framework = null,
        [Description("Native integer widths, e.g. [32,64]. Defaults to the host width.")] int[]? widths = null,
        [Description(BuildProperties)] Dictionary<string, string>? properties = null,
        CancellationToken cancellationToken = default)
        => Check(project, method, framework, widths, cancellationToken, mutation: MutationMode.Body, properties: properties);

    [McpServerTool(Name = "mutate_contracts")]
    [Description("Check which Ensures clauses direct callers need in a trusted C# or F# project built with CONTRACTS_FULL. " +
        "Withholds one guarantee at a time while retaining Requires. Inspect contracts[].callers for required or preserved proofs. " +
        "A failure under a weakened contract may be impossible for the real implementation. Does not edit source or assemblies.")]
    public Task<CallToolResult> MutateContracts(
        [Description("Path to a trusted .csproj or .fsproj under the server root.")] string project,
        [Description("Exact callee name or signature, e.g. Discount. Omit to scan all supported guarantees.")] string? method = null,
        [Description("Select a target framework for a multi-targeted project.")] string? framework = null,
        [Description("Native integer widths, e.g. [32,64]. Defaults to the host width.")] int[]? widths = null,
        [Description(BuildProperties)] Dictionary<string, string>? properties = null,
        CancellationToken cancellationToken = default)
        => Check(project, method, framework, widths, cancellationToken, mutation: MutationMode.Contracts, properties: properties);

    [McpServerTool(Name = "discover_rules")]
    [Description("Discover business invariants, witnesses and draft specs for an unannotated C# or F# workflow step (State, Command) -> State, " +
        "conditions for a decision method, or NoThrow and Throws declarations in discovery.methods[].suggestions. " +
        "Keep the full exception list together. Discovery cannot establish MustThrow. " +
        "Supports F# records, union commands and uint64 identities. Review discovery.methods[].advice and the initial state. " +
        "Read No suggestion reasons. Empty or incomplete discovery is inconclusive. Compile and verify accepted specs with prove_project. Does not edit source.")]
    public Task<CallToolResult> Discover(
        [Description("Path to a trusted .csproj or .fsproj under the server root.")] string project,
        [Description("Exact method name, e.g. Apply or apply.")] string method,
        [Description("Initial enum member, fieldless union case or pure record initializer method. Confirm the reported start if omitted.")] string? initial = null,
        [Description("Native integer widths, e.g. [32,64]. Defaults to the host width.")] int[]? widths = null,
        [Description("Select a target framework for a multi-targeted project.")] string? framework = null,
        [Description("Per-method discovery budget in milliseconds.")] int budgetMs = 15000,
        CancellationToken cancellationToken = default)
        => Check(project, method ?? "", framework, widths, cancellationToken, discovery: new(initial, budgetMs));

    sealed record Discovery(string? Initial, int BudgetMs);
    enum MutationMode { Body, Contracts }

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

    static string WriteSpec(string dir, string dll, string spec, string ext, string framework, string? nullable)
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
                string.IsNullOrEmpty(nullable) ? null : new XElement("Nullable", nullable),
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

    // Keep the server's Release build and temporary artifacts layout intact.
    // Projects and their build logic must already be trusted.
    static readonly HashSet<string> ReservedBuildProperties = new(StringComparer.OrdinalIgnoreCase)
    {
        "Configuration", "TargetFramework", "TargetFrameworks", "RuntimeIdentifier", "RuntimeIdentifiers",
        "CopyLocalLockFileAssemblies", "UseArtifactsOutput", "ArtifactsPath", "ArtifactsPivots",
        "ArtifactsProjectName", "OutDir", "OutputPath", "BaseOutputPath", "IntermediateOutputPath",
        "BaseIntermediateOutputPath", "TargetPath", "TargetDir", "ProjectAssetsFile", "RestorePackagesPath",
        "DirectoryBuildPropsPath", "DirectoryBuildTargetsPath", "CustomBeforeMicrosoftCommonTargets",
        "CustomAfterMicrosoftCommonTargets"
    };

    static async Task<(string Dll, string Framework, string? Nullable, bool ContractsFull)> Build(string file, string? framework, string work,
        string workingDirectory, CancellationToken token, Dictionary<string, string>? settings = null)
    {
        string targetFile = Path.Combine(work, Path.GetFileName(file) + ".json");
        // The prover reads package implementations beside the DLL, including for class libraries.
        var build = new ProcessStartInfo("dotnet", ["build", file, "-c", "Release", "-v:q", "--nologo",
            "--disable-build-servers", "-p:CopyLocalLockFileAssemblies=true",
            "--artifacts-path", Path.Combine(work, "artifacts"), "-t:Build",
            "-getProperty:TargetPath,TargetFramework,Nullable,DefineConstants", "-getResultOutputFile:" + targetFile])
        {
            WorkingDirectory = workingDirectory
        };
        if (framework != null)
        {
            build.ArgumentList.Add("--framework");
            build.ArgumentList.Add(framework);
        }
        if (settings != null)
        {
            // One literal global property per argument. MSBuild itself also
            // splits on commas and semicolons, even without a shell.
            var seen = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
            foreach (var (key, value) in settings)
            {
                if (!Regex.IsMatch(key, @"\A[A-Za-z_][A-Za-z0-9_]*\z") || !seen.Add(key) ||
                    value == null || !Regex.IsMatch(value, @"\A[A-Za-z0-9_][A-Za-z0-9_.+-]*\z"))
                    throw new ArgumentException("Use unique MSBuild property names and simple literal values such as ProofBuild=true.");
                if (ReservedBuildProperties.Contains(key) || key.StartsWith("MSBuild", StringComparison.OrdinalIgnoreCase))
                    throw new ArgumentException($"The proof server controls the MSBuild property {key}.");
                build.ArgumentList.Add($"-p:{key}={value}");
            }
        }
        var built = await Run(build, token);
        if (built.ExitCode != 0)
            throw new IOException("Build failed.\n" + built.Output + built.Errors);
        var properties = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(targetFile)).GetProperty("Properties");
        string? dll = properties.GetProperty("TargetPath").GetString();
        if (!File.Exists(dll))
            throw new IOException("Build produced no TargetPath. For a multi-targeted project specify framework.");
        var constants = properties.GetProperty("DefineConstants").GetString() ?? "";
        return (dll, properties.GetProperty("TargetFramework").GetString()!, properties.GetProperty("Nullable").GetString(),
            constants.Split([';', ',', ' ', '\t'], StringSplitOptions.RemoveEmptyEntries).Contains("CONTRACTS_FULL"));
    }

    async Task<CallToolResult> Check(string project, string? method, string? framework, int[]? widths,
        CancellationToken token, string? spec = null, string? language = null, Discovery? discovery = null,
        MutationMode? mutation = null, string[]? opaque = null, int? objectLimit = null, int budgetMs = DefaultBudgetMs,
        bool requireUnconditional = false, bool requireTrusted = false, Dictionary<string, string>? properties = null, bool lineCoverage = false,
        decimal? minLineCoverage = null, decimal? maxCrap = null, decimal? minBranchCoverage = null,
        bool withMutations = false, bool targetsOnly = false)
    {
        using var deadline = CancellationTokenSource.CreateLinkedTokenSource(token);
        if (minLineCoverage is < 0 or > 100) return Error("minLineCoverage must be between 0 and 100.");
        if (minBranchCoverage is < 0 or > 100) return Error("minBranchCoverage must be between 0 and 100.");
        if (withMutations && opaque is { Length: > 0 }) return Error("withMutations cannot use opaque helpers.");
        if (maxCrap is < 0) return Error("maxCrap must be nonnegative.");
        if (budgetMs <= 0) return Error("budgetMs must be positive.");
        if (requireTrusted && requireUnconditional) return Error("Choose either requireTrusted or requireUnconditional.");
        if (objectLimit is <= 0) return Error("objectLimit must be positive.");
        if (opaque?.Any(name => string.IsNullOrWhiteSpace(name) || !name.Contains("::", StringComparison.Ordinal)) == true)
            return Error("opaque entries must use Type::Method.");
        if (Outdated() is { } outdated) return Error(outdated);
        deadline.CancelAfter(budgetMs);
        string timeout = $"The {budgetMs} ms build and proof deadline expired. Unfinished checks are unresolved.";
        try
        {
            string target = ResolveProject(project);
            if (framework != null && !Regex.IsMatch(framework, @"\Anet[a-zA-Z0-9.\-]+\z"))
                throw new ArgumentException("Expected a .NET target framework such as net10.0.");
            if (method != null) ArgumentException.ThrowIfNullOrWhiteSpace(method);
            if (spec != null) ArgumentException.ThrowIfNullOrWhiteSpace(spec);
            if (widths != null && (widths.Length == 0 || widths.Any(w => w is not (16 or 32 or 64))))
                throw new ArgumentException("Choose native integer widths from 16, 32 and 64.");
            if (discovery?.Initial != null) ArgumentException.ThrowIfNullOrWhiteSpace(discovery.Initial);
            if (discovery?.BudgetMs <= 0) throw new ArgumentException("budgetMs must be positive.");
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
                var (dll, tfm, nullable, contractsFull) = await Build(target, framework, work, cwd, deadline.Token, properties);
                string targetAssembly = Path.GetFileNameWithoutExtension(dll);
                if (spec != null)
                {
                    string file = WriteSpec(work, dll, spec, ext, tfm, nullable);
                    (dll, _, _, _) = await Build(file, null, work, cwd, deadline.Token);
                }

                var prove = new ProcessStartInfo(Environment.ProcessPath!) { WorkingDirectory = work };
                if (Path.GetFileNameWithoutExtension(prove.FileName).Equals("dotnet", StringComparison.OrdinalIgnoreCase))
                    prove.ArgumentList.Add(typeof(ProofServer).Assembly.Location);
                foreach (string arg in new[] { dll, "--report", "json", "--timeout", "15" })
                    prove.ArgumentList.Add(arg);
                // Only the original project's policy can authorize a temporary build.
                string? policy = TrustPolicy.Find(cwd, root);
                if (policy != null && File.GetAttributes(policy).HasFlag(FileAttributes.ReparsePoint))
                    return Error("Trust policies through symbolic links are not supported.");
                prove.ArgumentList.Add("--trust-file");
                prove.ArgumentList.Add(policy ?? "none");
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
                if (objectLimit is int limit)
                {
                    prove.ArgumentList.Add("--object-limit");
                    prove.ArgumentList.Add(limit.ToString());
                }
                foreach (var name in opaque ?? [])
                {
                    prove.ArgumentList.Add("--opaque");
                    prove.ArgumentList.Add(name);
                }
                if (requireUnconditional) prove.ArgumentList.Add("--require-unconditional");
                if (requireTrusted) prove.ArgumentList.Add("--require-trusted");
                if (mutation != null)
                    prove.ArgumentList.Add(mutation == MutationMode.Body ? "--mutate" : "--mutate-contracts");
                if (discovery != null)
                {
                    prove.ArgumentList.Add("--suggest");
                    prove.ArgumentList.Add("--suggest-specs");
                    prove.ArgumentList.Add("--suggest-budget");
                    prove.ArgumentList.Add(discovery.BudgetMs.ToString());
                    if (discovery.Initial != null)
                    {
                        prove.ArgumentList.Add("--suggest-initial");
                        prove.ArgumentList.Add(discovery.Initial);
                    }
                }
                foreach (string key in new[] { "PROVE_ONLY", "PROVE_KEEP", "PROVE_REPORT", "PROVE_WIDTHS",
                    "DOTNETPROVE_CACHE_FILE", "DOTNETPROVE_SMALL_INPUTS" })
                    prove.Environment.Remove(key);
                // Always measure the saved project, even when the entry point is a temporary spec.
                if (lineCoverage || minLineCoverage != null || minBranchCoverage != null || maxCrap != null || withMutations)
                {
                    prove.ArgumentList.Add("--coverage-assembly");
                    prove.ArgumentList.Add(targetAssembly);
                    if (minLineCoverage is decimal minimum)
                    {
                        prove.ArgumentList.Add("--min-line-coverage");
                        prove.ArgumentList.Add(minimum.ToString(System.Globalization.CultureInfo.InvariantCulture));
                    }
                    if (withMutations) prove.ArgumentList.Add("--with-mutations");
                    if (minBranchCoverage is decimal branchMinimum)
                    {
                        prove.ArgumentList.Add("--min-branch-coverage");
                        prove.ArgumentList.Add(branchMinimum.ToString(System.Globalization.CultureInfo.InvariantCulture));
                    }
                    if (maxCrap is decimal maximum)
                    {
                        prove.ArgumentList.Add("--max-crap");
                        prove.ArgumentList.Add(maximum.ToString(System.Globalization.CultureInfo.InvariantCulture));
                    }
                }
                // Solver scratch files also disappear on cancellation.
                foreach (string key in new[] { "TMP", "TEMP", "TMPDIR" })
                    prove.Environment[key] = work;
                string progress = Path.Combine(work, "progress.jsonl");
                bool proof = mutation == null && discovery == null;
                if (proof) prove.Environment[ProofProgress.Variable] = progress;
                (int ExitCode, string Output, string Errors) result;
                try { result = await Run(prove, deadline.Token); }
                catch (OperationCanceledException) when (proof && !token.IsCancellationRequested)
                {
                    var partial = ProofProgress.Partial(progress, timeout);
                    return new CallToolResult { StructuredContent = partial,
                        Content = [new TextContentBlock { Text = partial.GetRawText() }] };
                }
                if (result.ExitCode is not (0 or 1) || string.IsNullOrWhiteSpace(result.Output))
                    return Error("Prover failed.\n" + result.Errors);
                JsonElement report;
                if (!contractsFull && spec == null && discovery == null)
                {
                    // The symbol alone cannot tell whether the project intended
                    // to include contracts. Keep legitimate marker-only checks.
                    if (JsonNode.Parse(result.Output) is not JsonObject annotated)
                        return Error("Expected a JSON object from the prover.");
                    annotated["buildWarnings"] = new JsonArray(
                        "Release DefineConstants omits CONTRACTS_FULL. Conditional contracts and specs may be absent. " +
                        "Check the returned methods and pass properties such as {\"ProofBuild\":\"true\"} if the project requires them.");
                    report = JsonSerializer.SerializeToElement(annotated);
                }
                else report = JsonSerializer.Deserialize<JsonElement>(result.Output);
                // An interrupted proof can return its checks without a coverage
                // summary. Preserve that report, including unfinished work.
                if (targetsOnly && report.TryGetProperty("lineCoverage", out var coverage))
                {
                    bool proofPartial = report.TryGetProperty("partial", out var incomplete) && incomplete.GetBoolean();
                    bool hasMutations = coverage.TryGetProperty("mutationAnalysis", out var mutations)
                        && mutations.ValueKind == JsonValueKind.Object;
                    // Branch evidence indexes the original checks array. Keep the
                    // referenced successes and rebase indices after filtering.
                    var targets = coverage.GetProperty("targets").Deserialize<ProofTarget[]>()!;
                    var branches = targets.SelectMany(t => t.uncoveredBranches).ToArray();
                    var referenced = branches.SelectMany(b => b.checks).ToHashSet();
                    var indices = new Dictionary<int, int>();
                    var checks = new List<JsonElement>();
                    int index = 0;
                    foreach (var check in report.GetProperty("checks").EnumerateArray())
                    {
                        if (referenced.Contains(index) || check.GetProperty("status").GetString() != "proved")
                        {
                            indices.Add(index, checks.Count);
                            checks.Add(check);
                        }
                        index++;
                    }
                    foreach (var branch in branches)
                        for (int i = 0; i < branch.checks.Length; i++)
                            branch.checks[i] = indices[branch.checks[i]];
                    report = JsonSerializer.SerializeToElement(new
                    {
                        expectationsMet = report.GetProperty("expectationsMet"), error = report.GetProperty("error"),
                        buildWarnings = report.TryGetProperty("buildWarnings", out var warnings) ? warnings : (JsonElement?)null,
                        available = coverage.GetProperty("available"), targets, checks,
                        mutationErrors = hasMutations ? mutations.GetProperty("errors") : (JsonElement?)null,
                        partial = proofPartial || withMutations && (!hasMutations || mutations.GetProperty("partial").GetBoolean())
                    });
                }
                var content = new List<ContentBlock> { new TextContentBlock { Text = report.GetRawText() } };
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
            return Error(timeout);
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException or ArgumentException or Win32Exception or JsonException)
        {
            return Error(ex.Message);
        }
    }

    // An update of the .NET tool removes the version this server started from.
    static string? Outdated()
    {
        var assembly = typeof(ProofServer).Assembly;
        if (File.Exists(Environment.ProcessPath) && (assembly.Location.Length == 0 || File.Exists(assembly.Location))) return null;
        return $"DotNetProve {assembly.GetName().Version!.ToString(3)} was updated or removed while this MCP server was running. " +
            "Restart or reconnect the dotnet-prove MCP server to use the installed version.";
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
