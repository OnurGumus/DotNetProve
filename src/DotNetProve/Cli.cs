// The command line: which assemblies the engine reads, and where z3 is.
//
//   dotnet prove <specs.dll> [options]
//
// The specs assembly is the one whose [Prove] methods and contracts are
// proved. The engine also needs the IL of everything they call: by default
// every assembly beside it that has IL, CoreLib and referenced shared
// libraries from the runtime the specs target (their TargetFramework,
// the newest installed patch of it), else the runtime the tool runs on.
//
//   --ref <a.dll>      another assembly to read (more than once)
//   --shim Name=file   substitute a proof model for a dependency (repeatable)
//   --corelib <p.dll>  this CoreLib (zerocore's System.Runtime.dll in zero
//                      mode) instead of the runtime's
//   --no-neighbours    only the specs, --ref and the CoreLib
//   -v, --verbose      list the assemblies read (on stderr)
//   --z3 <path>        the z3 binary (default: $Z3, then the one the tool's
//                      package ships, then z3 on PATH)
//   --only <name>      one spec (and the contracts it relies on)
//   --mutate           compare implementation changes and check reachable [Prove] callers
//   --strengthen-contracts try stronger Ensures without changing the implementation
//   --mutate-contracts remove one Ensures at a time from direct caller proofs
//   --workflow <file.json>     diagram a finite workflow and check its external rules
//   --suggest          discover contracts and attributes without changing source
//   --suggest-null-checks  include standalone null checks in discovery
//   --suggest-initial <state>  start workflow discovery from this state name
//   --suggest-specs    print copy-only state machine specs
//   --suggest-budget <ms>  per-method discovery budget (default 1000)
//   --use-bodies       accept a failing caller if checking direct callee bodies proves it
//   --check-callers    include direct callers of methods with Contract.Requires
//   --infer            suggest verified Requires and Ensures for supported methods
//   --fsharp-purity    check eligible F# functions for side effects
//   --widths <32,64>   native int widths to prove for (default: this
//                      process's)
//   --object-limit <n> additional objects per type or arrays per element type (default 4)
//   --jobs <n>         maximum simultaneous proofs (default up to 4)
//   --solver-memory <MB>  memory limit per Z3 process
//   --timeout <s>      seconds per Z3 question (default 300)
//   --budget <ms>      milliseconds for the whole run (default: no limit)
//   --zero-promotion-oom    check recoverable allocation failure during Zero exception promotion
//   --require-unconditional  fail proofs that rest on an unverified assumption
//   --replay           run counterexamples from trusted specs in child processes
//   --report msbuild   also print each problem as a compiler error,
//                      file(line,col): error PROVE001: ..., from the PDB
//                      (PROVE_REPORT=msbuild does the same)
//   --raw <z3> <a.dll> ... <specs.dll>
//                      zero-csharp's scripts/prove form: exactly these,
//                      the last holds the specs, widths 32,64
//
// PROVE_ONLY, PROVE_WIDTHS, PROVE_TIMEOUT and PROVE_KEEP still work.

using System.Globalization;
using System.Reflection.Metadata;
using System.Reflection.PortableExecutable;

sealed record Options(string Z3, List<string> Assemblies, string? Only, int[] Widths, bool Msbuild, bool Replay, bool FSharpPurity, int Jobs, bool Infer = false, bool Suggest = false, int SuggestBudget = 1000, bool SuggestNullChecks = false, string? SuggestInitial = null, bool SuggestSpecs = false, bool Json = false)
{
    public const int DefaultObjectLimit = 4;
    public int ObjectLimit { get; init; } = DefaultObjectLimit;
    public IReadOnlyList<string> Opaque { get; init; } = [];
    public IReadOnlySet<string> AllowedAssumptions { get; init; } = new HashSet<string>();
    public bool ZeroPromotionOom { get; init; }
    public string? WorkflowFile { get; init; }
    public string? TrustFile { get; init; }
    public bool RequireTrusted { get; init; }
    public bool RequireUnconditional { get; init; }
    public int SolverMemoryMb { get; init; } = SolverRules.DefaultMemoryMb(
        GC.GetGCMemoryInfo().TotalAvailableMemoryBytes, Jobs);
    public int? BudgetMs { get; init; }
    public bool UseBodies { get; init; }
    public bool CheckCallers { get; init; }
    public bool Coverage { get; init; }
    public string? CoverageAssembly { get; init; }
    public decimal? MinLineCoverage { get; init; }
    public decimal? MaxCrap { get; init; }
    public decimal? MinBranchCoverage { get; init; }
    public string? Diff { get; init; }
    public string? SaveBaseline { get; init; }
    public string? Baseline { get; init; }
    public bool FailOnRegression { get; init; }
    public bool WithMutations { get; init; }
    public bool Mutate { get; init; }
    public bool StrengthenContracts { get; init; }
    public bool MutateContracts { get; init; }
    public IReadOnlyList<Shim> Shims { get; init; } = [];
}

static class Cli
{
    const string Usage = "usage: dotnet prove <specs.dll> [--ref a.dll] [--shim Name=model.dll] [--corelib p.dll] [--no-neighbours] [-v] [--z3 path] [--only name] [--check-callers] [--use-bodies] [--workflow file.json | --mutate | --mutate-contracts | --strengthen-contracts | --infer | --suggest [--suggest-budget ms] [--suggest-null-checks] [--suggest-initial state] [--suggest-specs]] [--fsharp-purity] [--widths 32,64] [--zero-promotion-oom] [--object-limit n] [--opaque Type::Method] [--trust-file path] [--require-trusted | --require-unconditional [--allow-assumption Type::Method]] [--solver-memory MB] [--timeout s] [--budget ms] [--jobs n] [--replay] [--coverage] [--coverage-assembly name] [--min-line-coverage percent] [--max-crap score] [--min-branch-coverage percent] [--diff ref] [--save-baseline file] [--baseline file [--fail-on-regression]] [--with-mutations] [--report text|msbuild|json]\n"
        + "       " + RulesEngineCheck.Usage + "\n"
        + "       dotnet prove --raw <z3> <assembly.dll> ... <specs.dll>"
#if !PROVE_ENGINE_ONLY
        + "\n       dotnet prove mcp [--root <trusted-directory>]"
        + "\n       dotnet prove skill"
        + "\n       " + ProofFsi.Usage
        + "\n       " + LessonRunner.Usage
        + "\n       dotnet prove annotations <fsharp|csharp> [output-file]"
        + "\n       " + ProofExport.Export.Usage
#endif
        ;

    static string? s_report;

    public static Options? Parse(string[] args)
    {
        string? reportEnv = Environment.GetEnvironmentVariable("PROVE_REPORT");
        if (reportEnv is { Length: > 0 } and not ("msbuild" or "text" or "json"))
            return Fail($"PROVE_REPORT is msbuild, text or json, not {reportEnv}");
        s_report = reportEnv;
        string? only = Environment.GetEnvironmentVariable("PROVE_ONLY");
        bool onlySpecified = false;
        string? widthText = Environment.GetEnvironmentVariable("PROVE_WIDTHS");
        int jobs = Math.Min(4, Environment.ProcessorCount);
        if (args.Length > 0 && args[0] == "--raw")
        {
            if (args.Length < 3)
                return Fail(Usage);
            return Make(Z3Path(args[1]), args.Skip(2).ToList(), only, widthText ?? "32,64", jobs);
        }

        string? specs = null, corelib = null, z3 = null;
        var refs = new List<string>();
        var shims = new List<Shim>();
        var opaque = new List<string>();
        var allowed = new HashSet<string>(StringComparer.Ordinal);
        int? budget = null, runBudget = null, solverMemory = null;
        int objectLimit = Options.DefaultObjectLimit;
        bool coverage = false;
        string? coverageAssembly = null;
        decimal? minLineCoverage = null, maxCrap = null, minBranchCoverage = null;
        string? diff = null, saveBaseline = null, baseline = null;
        bool failOnRegression = false, withMutations = false;
        bool zeroPromotionOom = false;
        bool suggestNullChecks = false, suggestSpecs = false, requireUnconditional = false, mutate = false, mutateContracts = false, strengthen = false;
        string? initial = null, trustFile = null, workflow = null;
        bool requireTrusted = false;
        bool useBodies = false, checkCallers = false, neighbours = true, verbose = false, replay = false, fsharpPurity = false, infer = false, suggest = false;
        try
        {
        for (int i = 0; i < args.Length; i++)
        {
            string a = args[i];
            string Next() => i + 1 < args.Length ? args[++i] : throw new ArgumentException($"{a} needs a value");
            switch (a)
            {
                case "--coverage": coverage = true; break;
                case "--with-mutations": withMutations = coverage = true; break;
                case "--fail-on-regression": failOnRegression = true; break;
                case "--diff":
                case "--save-baseline":
                case "--baseline":
                    string value = Next();
                    if (string.IsNullOrWhiteSpace(value) || value.StartsWith('-')) return Fail(a + " needs a value");
                    if (a == "--diff") diff = value;
                    else if (a == "--save-baseline") saveBaseline = value;
                    else baseline = value;
                    coverage = true;
                    break;
                case "--coverage-assembly":
                    if (coverageAssembly != null || string.IsNullOrWhiteSpace(coverageAssembly = Next()) || coverageAssembly.StartsWith('-'))
                        return Fail("--coverage-assembly needs one assembly name without the file extension");
                    coverage = true;
                    break;
                case "--min-branch-coverage":
                case "--min-line-coverage":
                case "--max-crap":
                    bool minimum = a != "--max-crap";
                    if (!decimal.TryParse(Next(), NumberStyles.AllowDecimalPoint, CultureInfo.InvariantCulture, out decimal threshold)
                        || minimum && threshold > 100)
                        return Fail(a + (minimum ? " needs a percentage from 0 to 100" : " needs a nonnegative score"));
                    if ((a == "--min-branch-coverage" ? minBranchCoverage : minimum ? minLineCoverage : maxCrap) != null) return Fail(a + " was given twice");
                    if (a == "--min-branch-coverage") minBranchCoverage = threshold;
                    else if (minimum) minLineCoverage = threshold;
                    else maxCrap = threshold;
                    coverage = true;
                    break;
                case "--strengthen-contracts": strengthen = true; break;
                case "--mutate-contracts": mutateContracts = true; break;
                case "--mutate": mutate = true; break;
                case "--allow-assumption":
                    string witness = Next();
                    if (witness.Split("::") is not [var owner, var method] || string.IsNullOrWhiteSpace(owner)
                        || string.IsNullOrWhiteSpace(method) || witness.StartsWith('-') || witness.Contains('('))
                        return Fail("--allow-assumption needs a trusted contract name Type::Method");
                    allowed.Add(witness);
                    break;
                case "--zero-promotion-oom": zeroPromotionOom = true; break;
                case "--trust-file":
                    string policy = Next();
                    trustFile = policy == "none" ? "" : Path.GetFullPath(policy);
                    break;
                case "--require-trusted": requireTrusted = true; break;
                case "--require-unconditional": requireUnconditional = true; break;
                case "--workflow":
                    if (workflow != null || string.IsNullOrWhiteSpace(workflow = Next()) || workflow.StartsWith('-'))
                        return Fail("--workflow needs one JSON file");
                    break;
                case "--suggest": suggest = true; break;
                case "--suggest-null-checks": suggestNullChecks = true; break;
                case "--suggest-initial":
                    initial = Next();
                    if (string.IsNullOrWhiteSpace(initial) || initial.StartsWith('-')) return Fail("--suggest-initial needs a state name");
                    break;
                case "--suggest-specs": suggestSpecs = true; break;
                case "--suggest-budget":
                    if (!int.TryParse(Next(), out int ms) || ms <= 0) return Fail("--suggest-budget needs positive milliseconds");
                    budget = ms;
                    break;
                case "--use-bodies": useBodies = true; break;
                case "--check-callers": checkCallers = true; break;
                case "--infer": infer = true; break;
                case "--replay": replay = true; break;
                case "--fsharp-purity": fsharpPurity = true; break;
                case "--shim": shims.Add(Shim.Parse(Next())); break;
                case "--ref": refs.Add(Next()); break;
                case "--corelib": corelib = Next(); break;
                case "--no-neighbours": neighbours = false; break;
                case "-v" or "--verbose": verbose = true; break;
                case "--z3": z3 = Next(); break;
                case "--only":
                    if (onlySpecified) return Fail("--only accepts one method name");
                    only = Next();
                    onlySpecified = true;
                    break;
                case "--report":
                    if (Next() is var r && r is not ("msbuild" or "text" or "json"))
                        return Fail("--report is msbuild, text or json");
                    else
                        s_report = r;
                    break;
                case "--widths": widthText = Next(); break;
                case "--opaque":
                    string helper = Next();
                    if (!helper.Contains("::", StringComparison.Ordinal)) return Fail("--opaque needs Type::Method");
                    opaque.Add(helper);
                    break;
                case "--object-limit":
                    if (!int.TryParse(Next(), out objectLimit) || objectLimit < 1)
                        return Fail("--object-limit needs a positive integer");
                    break;
                case "--jobs":
                    if (!int.TryParse(Next(), out jobs) || jobs < 1)
                        return Fail("--jobs needs a positive number of workers");
                    break;
                case "--solver-memory":
                    if (!int.TryParse(Next(), out int mb) || mb < 1)
                        return Fail("--solver-memory needs a positive number of megabytes");
                    solverMemory = mb;
                    break;
                case "--timeout":
                    if (Next() is var t && (!int.TryParse(t, out int seconds) || seconds < 0))
                        return Fail("--timeout needs a nonnegative number of seconds");
                    Environment.SetEnvironmentVariable("PROVE_TIMEOUT", t);
                    break;
                case "--budget":
                    if (!int.TryParse(Next(), out int limit) || limit <= 0) return Fail("--budget needs positive milliseconds");
                    runBudget = limit;
                    break;
                case "-h" or "--help": Console.WriteLine(Usage); return null;
                default:
                    if (a.StartsWith('-') || specs is not null)
                        return Fail($"unexpected argument {a}\n{Usage}");
                    specs = a;
                    break;
            }
        }
        }
        catch (ArgumentException e)
        {
            return Fail(e.Message);
        }
        if (workflow != null && (only != null || suggest || infer || mutate || mutateContracts || strengthen ||
            coverage || checkCallers || useBodies || replay || fsharpPurity || shims.Count > 0 || opaque.Count > 0 ||
            requireTrusted || requireUnconditional || trustFile != null || s_report == "msbuild"))
            return Fail("--workflow selects its own transition and rules. Use a separate run for other checks and text or JSON for the report.");
        if (strengthen && (mutate || mutateContracts)) return Fail("choose one mutation mode");
        mutateContracts |= strengthen;
        if (failOnRegression && baseline == null) return Fail("--fail-on-regression requires --baseline");
        if (withMutations && (shims.Count > 0 || opaque.Count > 0 || replay || infer || fsharpPurity))
            return Fail("--with-mutations requires a verification run without shims, opaque calls, replay, inference or F# purity mode");
        if (coverage && (mutate || mutateContracts || suggest))
            return Fail("proof coverage cannot be combined with mutation analysis or --suggest");
        if (useBodies && (mutate || mutateContracts || suggest || infer || strengthen))
            return Fail("--use-bodies requires a verification run without inference or mutation analysis");
        if (checkCallers && (mutate || mutateContracts || suggest))
            return Fail("--check-callers cannot be combined with mutation analysis or --suggest");
        if (requireTrusted && (requireUnconditional || mutate || mutateContracts || suggest))
            return Fail("--require-trusted cannot be combined with --require-unconditional, mutation analysis or --suggest");
        if (allowed.Count != 0 && !requireUnconditional) return Fail("--allow-assumption requires --require-unconditional");
        if (mutate && mutateContracts) return Fail("choose either --mutate or --mutate-contracts");
        if (requireUnconditional && (mutate || mutateContracts))
            return Fail("--require-unconditional cannot be combined with mutation analysis");
        if (opaque.Count != 0 && (mutate || mutateContracts || replay || suggest || infer))
            return Fail("--opaque cannot be combined with mutation, --replay, --suggest or --infer");
        if ((mutate || mutateContracts) && (shims.Count > 0 || replay || suggest || infer || fsharpPurity || s_report == "msbuild"))
            return Fail("mutation analysis cannot be combined with --shim, --replay, --suggest, --infer, --fsharp-purity or --report msbuild");
        if (shims.Count > 0 && (replay || suggest || infer))
            return Fail("--shim cannot be combined with --replay, --infer or --suggest");
        if (suggestNullChecks && !suggest) return Fail("--suggest-null-checks requires --suggest");
        if (initial != null && !suggest) return Fail("--suggest-initial requires --suggest");
        if (suggestSpecs && !suggest) return Fail("--suggest-specs requires --suggest");
        if (budget != null && !suggest) return Fail("--suggest-budget requires --suggest");
        if (runBudget != null && suggest)
            return Fail("--budget cannot be combined with --suggest");
        if (specs is null)
            return Fail(Usage);
        if (!File.Exists(specs))
            return Fail($"no file {specs}");
        specs = Path.GetFullPath(specs);
        if (!HasIL(specs))
            return Fail($"{specs} cannot be read, or is not a .NET assembly with code (a reference assembly, a native file or an apphost?)");

        z3 ??= Environment.GetEnvironmentVariable("Z3") is { Length: > 0 } fromEnv ? fromEnv : Bundled() ?? FindOnPath("z3");
        z3 = z3 is null ? null : Z3Path(z3);  // Make reports a missing one

        // A self-contained build has its CoreLib beside it: that one runs.
        string besideCoreLib = Path.Combine(Path.GetDirectoryName(specs)!, "System.Private.CoreLib.dll");
        corelib ??= File.Exists(besideCoreLib) ? besideCoreLib : TargetCoreLib(specs);
        if (corelib is null)
            return Fail("this tool runs without a CoreLib file to read (a single-file build?): pass --corelib");
        var list = new List<string> { Path.GetFullPath(corelib) };
        foreach (string r in refs)
        {
            if (!File.Exists(r))
                return Fail($"no file {r}");
            list.Add(Path.GetFullPath(r));
        }
        if (neighbours)
            foreach (string f in Directory.EnumerateFiles(Path.GetDirectoryName(specs)!, "*.dll").Order())
                if (f != specs && Path.GetFileName(f) != "System.Private.CoreLib.dll" && HasIL(f))
                    list.Add(f);
        // One copy of each: a name given twice would make every method in it
        // ambiguous, and so not followed.
        list = list.Distinct(StringComparer.Ordinal).Where(f => f != specs).ToList();
        var models = new HashSet<string>(StringComparer.Ordinal);
        foreach (var shim in shims)
        {
            if (shim.Path == specs || shim.Path == Path.GetFullPath(corelib))
                return Fail("--shim cannot use the specs or core library as a model");
            if (!models.Add(shim.Path))
                return Fail("each --shim needs its own model assembly");
            list.Remove(shim.Path); // A model beside the specs is not also a dependency.
        }
        if (neighbours)
        {
            try { AddFrameworkReferences(list, specs, corelib); }
            catch (BadImageFormatException e) { return Fail("Invalid IL: " + e.Message); }
        }
        list.Add(specs);
        if (verbose)
        {
            foreach (string f in list)
                Console.Error.WriteLine("reading " + f);
            foreach (var shim in shims)
                Console.Error.WriteLine($"modeling {shim.Target} with {shim.Path}");
        }
        var options = Make(z3, list, only, widthText ?? (IntPtr.Size * 8).ToString(), jobs, replay, fsharpPurity, infer, suggest);
        return options is null ? null : options with { SolverMemoryMb = solverMemory ?? options.SolverMemoryMb, Shims = shims, ObjectLimit = objectLimit, Opaque = opaque, SuggestBudget = budget ?? options.SuggestBudget, SuggestNullChecks = suggestNullChecks,
            MinBranchCoverage = minBranchCoverage, WithMutations = withMutations, Diff = diff,
            SaveBaseline = saveBaseline, Baseline = baseline, FailOnRegression = failOnRegression,
            Coverage = coverage, CoverageAssembly = coverageAssembly, MinLineCoverage = minLineCoverage, MaxCrap = maxCrap,
            WorkflowFile = workflow, SuggestInitial = initial, SuggestSpecs = suggestSpecs, RequireUnconditional = requireUnconditional,
            RequireTrusted = requireTrusted, TrustFile = trustFile == "" ? null :
                trustFile ?? TrustPolicy.Find(Path.GetDirectoryName(specs)!),
            ZeroPromotionOom = zeroPromotionOom, AllowedAssumptions = allowed, BudgetMs = runBudget, CheckCallers = checkCallers, UseBodies = useBodies, Mutate = mutate, MutateContracts = mutateContracts, StrengthenContracts = strengthen };
    }

    // z3 as given: a path that exists (a bare name too, in the current
    // directory), or a name on PATH; null if neither.
    static string? Z3Path(string z3)
        => z3.Contains(Path.DirectorySeparatorChar) || z3.Contains('/') ? (File.Exists(z3) ? z3 : null)
           : File.Exists(z3) ? Path.GetFullPath(z3) : FindOnPath(z3);

    static Options? Make(string? z3, List<string> assemblies, string? only, string widthText, int jobs, bool replay = false, bool fsharpPurity = false, bool infer = false, bool suggest = false)
    {
        if (only != null && string.IsNullOrWhiteSpace(only)) return Fail("--only needs a nonblank method name");
        if (suggest && (infer || replay)) return Fail("--suggest cannot be combined with --infer or --replay");
        if (z3 is null)
            return Fail("z3 not found: pip install z3-solver, brew install z3 or apt install z3; or pass --z3 / set Z3"
                + (s_bundledProblem is null ? "" : $" ({s_bundledProblem})"));
        var widths = new List<int>();
        foreach (string w in widthText.Split(',', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries))
        {
            if (w is not ("16" or "32" or "64"))
                return Fail($"a native int width is 16, 32 or 64, not {w}");
            widths.Add(int.Parse(w));
        }
        if (widths.Count == 0)
            return Fail("no native int width given");
        return new(z3, assemblies, only, widths.ToArray(), s_report == "msbuild", replay, fsharpPurity, jobs, infer, suggest, Json: s_report == "json");
    }

    // Follow metadata references only. Explicit references and app-local
    // assemblies take precedence even when the file was renamed.
    static void AddFrameworkReferences(List<string> files, string specs, string corelib)
    {
        var runtime = new FileInfo(corelib).Directory!;
        if (runtime.Parent?.Name != "Microsoft.NETCore.App" || runtime.Parent.Parent is not { } shared) return;
        if (!Version.TryParse(runtime.Name.Split('-')[0], out var version)) return;
        var folders = new List<string> { runtime.FullName };
        foreach (string framework in new[] { "Microsoft.AspNetCore.App", "Microsoft.WindowsDesktop.App" })
        {
            string root = Path.Combine(shared.FullName, framework);
            if (!Directory.Exists(root)) continue;
            var folder = Directory.EnumerateDirectories(root)
                .Where(d => Version.TryParse(Path.GetFileName(d).Split('-')[0], out var v) &&
                    v.Major == version.Major && v.Minor == version.Minor)
                .OrderBy(d => !Path.GetFileName(d).Contains('-'))
                .ThenBy(d => Path.GetFileName(d), Comparer<string>.Create(CompareRuntimeVersions))
                .LastOrDefault();
            if (folder != null) folders.Add(folder);
        }

        var known = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
        var pending = new Queue<System.Reflection.AssemblyName>();
        void Read(string path)
        {
            var module = new Module(path);
            using var pe = module.Pe;
            var r = module.R;
            known.Add(module.AssemblyName);
            // Keep the built-in System.* models. Importing all their internals
            // can shadow a model or make unrelated receiver types ambiguous.
            // Load a System library when an ownership signature needs its type.
            var signatures = module.OwnershipSignatureAssemblies();
            foreach (var h in r.AssemblyReferences)
            {
                var reference = r.GetAssemblyReference(h);
                // ILOpCode locals need the selected runtime's actual enum storage.
                if (!r.StringComparer.StartsWith(reference.Name, "System.") || signatures.Contains(h)
                    || r.StringComparer.Equals(reference.Name, "System.Reflection.Metadata"))
                    pending.Enqueue(reference.GetAssemblyName());
            }
        }
        Read(specs);
        known.Add("System.Private.CoreLib");
        foreach (string file in files.Skip(1)) Read(file);
        while (pending.TryDequeue(out var reference))
        {
            string name = reference.Name!;
            if (known.Contains(name) || name.IndexOfAny(['/', '\\', ':']) >= 0) continue;
            foreach (string folder in folders)
            {
                string path = Path.Combine(folder, name + ".dll");
                if (!File.Exists(path) || !HasIL(path)) continue;
                var identity = System.Reflection.AssemblyName.GetAssemblyName(path);
                if (!World.SatisfiesReference(reference, identity)) continue;
                Read(path);
                files.Add(path);
                break;
            }
        }
    }

    // The CoreLib of the shared runtime the assembly targets: for
    // ".NETCoreApp,Version=v8.0", the newest 8.0.x installed beside the
    // runtime this tool runs on. One built for .NET Standard or .NET
    // Framework, or a version not installed, gets this runtime's, with a
    // note (on stderr, so the report stays the same).
    static string? TargetCoreLib(string assembly)
    {
        string own = typeof(object).Assembly.Location;
        // A single-file or self-contained tool has no shared runtime folder
        // to look in (and, single-file, no CoreLib path at all).
        string? shared = own.Length > 0 ? Path.GetDirectoryName(Path.GetDirectoryName(own)) : null;
        string? framework = TargetFramework(assembly);
        if (shared is null || Path.GetFileName(shared) != "Microsoft.NETCore.App")
        {
            string mine = $".NETCoreApp,Version=v{Environment.Version.Major}.{Environment.Version.Minor}";
            if (own.Length > 0 && framework != mine)
                Console.Error.WriteLine($"note: {Path.GetFileName(assembly)} targets {framework ?? "no framework it names"}, and this tool has no shared runtime to find its CoreLib in; proving against the tool's own (.NET {Environment.Version})");
            return own.Length > 0 ? own : null;
        }
        if (framework is null || !framework.StartsWith(".NETCoreApp,Version=v", StringComparison.Ordinal)
            || !Version.TryParse(framework[".NETCoreApp,Version=v".Length..], out var wanted))
        {
            Console.Error.WriteLine($"note: {Path.GetFileName(assembly)} targets {framework ?? "no framework it names"}; proving against {Path.GetFileName(Path.GetDirectoryName(own))}'s CoreLib");
            return own;
        }
        // .../shared/Microsoft.NETCore.App/<version>/System.Private.CoreLib.dll,
        // chosen as the host's default roll-forward (Minor) does: the target's
        // major.minor, else the lowest higher minor of the same major; in it,
        // the newest release by SemVer, or the newest preview (preview.10
        // after preview.9) only when no release is installed. A runtimeconfig's
        // rollForward or DOTNET_ROLL_FORWARD isn't followed.
        var sameMajor = Directory.EnumerateDirectories(shared)
            .Select(d => (Dir: d, Name: Path.GetFileName(d), V: Version.TryParse(Path.GetFileName(d).Split('-')[0], out var v) ? v : null))
            .Where(x => x.V is not null && x.V.Major == wanted.Major && x.V.Minor >= wanted.Minor
                        && File.Exists(Path.Combine(x.Dir, "System.Private.CoreLib.dll")))
            .ToList();
        int minor = sameMajor.Count == 0 ? wanted.Minor : sameMajor.Min(x => x.V!.Minor);
        var best = sameMajor.Where(x => x.V!.Minor == minor)
            .OrderBy(x => !x.Name.Contains('-'))
            .ThenBy(x => x.Name, Comparer<string>.Create(CompareRuntimeVersions))
            .LastOrDefault();
        if (best.Dir is null)
        {
            Console.Error.WriteLine($"note: {Path.GetFileName(assembly)} targets .NET {wanted}, which isn't installed in {shared}; proving against {Path.GetFileName(Path.GetDirectoryName(own))}'s CoreLib");
            return own;
        }
        if (minor != wanted.Minor)
            Console.Error.WriteLine($"note: {Path.GetFileName(assembly)} targets .NET {wanted}, which isn't installed; proving against {best.Name}'s CoreLib, as the host rolls forward");
        return Path.Combine(best.Dir, "System.Private.CoreLib.dll");
    }

    // SemVer order of runtime folder names ("8.0.10", "11.0.0-preview.9.1"):
    // the version, then a release after any prerelease, then the prerelease
    // labels part by part, numbers as numbers.
    static int CompareRuntimeVersions(string a, string b)
    {
        string[] pa = a.Split('-', 2), pb = b.Split('-', 2);
        int c = Version.Parse(pa[0]).CompareTo(Version.Parse(pb[0]));
        if (c != 0)
            return c;
        if (pa.Length != pb.Length)
            return pa.Length == 1 ? 1 : -1;
        if (pa.Length == 1)
            return 0;
        string[] la = pa[1].Split('.'), lb = pb[1].Split('.');
        for (int i = 0; i < Math.Min(la.Length, lb.Length); i++)
        {
            bool na = long.TryParse(la[i], out long x), nb = long.TryParse(lb[i], out long y);
            c = na && nb ? x.CompareTo(y) : na != nb ? (na ? -1 : 1) : string.CompareOrdinal(la[i], lb[i]);
            if (c != 0)
                return c;
        }
        return la.Length.CompareTo(lb.Length);
    }

    // The assembly's [System.Runtime.Versioning.TargetFramework] name, or
    // null (none, or not readable).
    static string? TargetFramework(string path)
    {
        try
        {
            using var pe = new PEReader(File.OpenRead(path));
            var r = pe.GetMetadataReader();
            foreach (var ca in r.GetAssemblyDefinition().GetCustomAttributes())
            {
                var a = r.GetCustomAttribute(ca);
                if (a.Constructor.Kind != HandleKind.MemberReference
                    || r.GetMemberReference((MemberReferenceHandle)a.Constructor).Parent is not { Kind: HandleKind.TypeReference } t)
                    continue;
                var tr = r.GetTypeReference((TypeReferenceHandle)t);
                if (r.GetString(tr.Name) != "TargetFrameworkAttribute" || r.GetString(tr.Namespace) != "System.Runtime.Versioning")
                    continue;
                var blob = r.GetBlobReader(a.Value);
                blob.ReadUInt16();  // prolog
                return blob.ReadSerializedString();
            }
        }
        catch (Exception e) when (e is BadImageFormatException or InvalidOperationException or IOException or UnauthorizedAccessException) { }
        return null;
    }

    // An assembly with code: not a native library, nor a reference
    // assembly (its bodies are throw null) nor a facade of type forwards.
    internal static bool HasIL(string path)
    {
        try
        {
            using var pe = new PEReader(File.OpenRead(path));
            if (!pe.HasMetadata)
                return false;
            var r = pe.GetMetadataReader();
            if (!r.IsAssembly || r.MethodDefinitions.Count == 0)
                return false;
            foreach (var ca in r.GetAssemblyDefinition().GetCustomAttributes())
            {
                var c = r.GetCustomAttribute(ca).Constructor;
                if (c.Kind == HandleKind.MemberReference
                    && r.GetMemberReference((MemberReferenceHandle)c).Parent is { Kind: HandleKind.TypeReference } t
                    && r.GetString(r.GetTypeReference((TypeReferenceHandle)t).Name) == "ReferenceAssemblyAttribute")
                    return false;
            }
            return true;
        }
        catch (Exception e) when (e is BadImageFormatException or IOException or UnauthorizedAccessException)
        {
            return false;
        }
    }

    // The z3 a platform's tool package ships, in z3/ beside the tool, if it
    // runs here: the Linux builds need glibc 2.27 (x64) or 2.38 (arm64), the
    // macOS ones macOS 13. One that doesn't run leaves the choice to PATH,
    // and s_bundledProblem says why, for the error when PATH has none.
    // NuGet doesn't always keep a file's execute bit: it is set back here.
    static string? s_bundledProblem;

    static string? Bundled()
    {
        string path = Path.Combine(AppContext.BaseDirectory, "z3", OperatingSystem.IsWindows() ? "z3.exe" : "z3");
        if (!File.Exists(path))
            return null;
        try
        {
            if (!OperatingSystem.IsWindows())
            {
                var mode = File.GetUnixFileMode(path);
                if ((mode & UnixFileMode.UserExecute) == 0)
                    File.SetUnixFileMode(path, mode | UnixFileMode.UserExecute | UnixFileMode.GroupExecute | UnixFileMode.OtherExecute);
            }
            using var p = System.Diagnostics.Process.Start(new System.Diagnostics.ProcessStartInfo(path, ["-version"])
                { RedirectStandardOutput = true, RedirectStandardError = true }) ?? throw new IOException("Could not start bundled Z3.");
            // Both read in the background: one that hangs with its output
            // open mustn't hang us past the wait.
            var error = p.StandardError.ReadToEndAsync();
            var outputRead = p.StandardOutput.ReadToEndAsync();
            if (!p.WaitForExit(30_000))
            {
                p.Kill(entireProcessTree: true);
                s_bundledProblem = $"the bundled {path} didn't answer -version in 30 s";
                return null;
            }
            if (!outputRead.Wait(5_000))
            {
                s_bundledProblem = $"the bundled {path} exited, but something it started keeps its output open";
                return null;
            }
            string output = outputRead.Result;
            if (p.ExitCode == 0 && output.Contains("Z3 version", StringComparison.Ordinal))
                return path;
            s_bundledProblem = $"the bundled {path} doesn't run here (exit {p.ExitCode}): {(error.Wait(5_000) ? error.Result.Trim() : "")}";
        }
        catch (Exception e) when (e is UnauthorizedAccessException or IOException or System.ComponentModel.Win32Exception or AggregateException)
        {
            s_bundledProblem = $"the bundled {path} can't be run: {(e as AggregateException)?.InnerException?.Message ?? e.Message}";
        }
        return null;
    }

    static string? FindOnPath(string name)
    {
        foreach (string dir in (Environment.GetEnvironmentVariable("PATH") ?? "").Split(Path.PathSeparator))
            foreach (string n in OperatingSystem.IsWindows() ? new[] { name + ".exe", name } : new[] { name })
                if (dir.Length > 0 && File.Exists(Path.Combine(dir, n)))
                    return Path.Combine(dir, n);
        return null;
    }

    // Parse failures can precede --report or be caused by --report
    // itself. Keep one recognizable code on stderr in every mode.
    public static void Error(string message) => Console.Error.WriteLine("prove: error PROVE002: " + message);

    static Options? Fail(string message)
    {
        Error(message);
        return null;
    }
}
