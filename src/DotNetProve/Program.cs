// Proves properties of zerocore's integer and span code with Z3, for every
// input.
//
// Why: the fuzz harnesses (scripts/*-check, *-fuzz) compare zerocore with
// .NET on a sample of inputs. Bit tricks, overflow guards and fast paths fail
// on one input in billions, and the software fallbacks the C64, DOS and
// WebAssembly run are the paths the host, with its popcnt and lzcnt, never
// takes. Z3 answers "is there any input where this is false?" over all 2^32
// or 2^64 of them, and names the input when there is.
//
// A spec is a static method marked [Prove] that returns bool, in
// specs/Specs.cs. The check reads its IL and the IL of everything it calls
// (zerocore's own methods, inlined), runs it on symbolic arguments and asks
// Z3 for arguments that make it:
//
//   return false                  the property itself
//   fail a Debug.Assert           in the spec or in anything it calls
//   throw or call FailFast        a path the spec's inputs shouldn't reach
//   divide by zero or overflow    div/rem with 0, MinValue / -1
//   shift by the width or more    IL leaves the result unspecified
//   index a span out of range     its indexer and Slice, as .NET throws
//   read or write outside memory  any load or store through a ref, also
//                                 one made by Unsafe.Add, ReadUnaligned or
//                                 MemoryMarshal.GetReference, which nothing
//                                 checks at run time
//
// Prove.Assume(c) in a spec limits its inputs (a precondition). A method
// marked [ProveFails] instead must fail: those keep the check honest. With
// a reason "skipped: ..." it must be skipped for that reason instead.
// X.IsSupported of hardware intrinsics is false: the proof covers the
// software path, the one the 8-, 16- and 32-bit targets run. Each spec is
// proved for each native int width in PROVE_WIDTHS (check.sh sets them per
// zerocore build).
//
// Loops with Prove.Invariant and Prove.Decreases use induction (Loops.cs).
// Other loops unroll, up to Limit visits of each instruction in the whole spec
// (nested loops count together): a loop with a constant bound within that
// runs exactly; one that runs on past it is reported unless Z3 proves it
// can't.
//
// Spans: a span argument of a spec is any length and any contents, in
// memory of its own: two span arguments never overlap. An unannotated loop over a span
// unrolls, so a spec that has one bounds the length with Prove.UpTo, and its
// result says "proved for spans up to N items": nothing longer is proved.
// A span's own members (indexer, Slice, Length), MemoryMarshal.GetReference
// and Unsafe's are modelled as .NET defines them, not read from zerocore:
// what is proved is the code that uses them. Memory is bytes, little-
// endian, as on every target: a region per span argument and per local
// whose address is taken (an out argument), each with its size, so a read
// through a ref is checked against the memory it points into.
//
// Contracts (System.Diagnostics.Contracts, built with CONTRACTS_FULL): a
// method that calls Contract.Requires or Ensures is proved on its own, the
// way Code Contracts' static checker did. Its contract block runs before
// the body, where its Requires are assumed and OldValue keeps its values,
// and again after each return, where its Ensures must hold of the memory
// left and of Contract.Result<T>(), the value returned. A call to it doesn't
// run its body: the block runs before the call on the caller's arguments,
// so its Requires are checked there ("breaks the Requires of X") against
// what the caller knows, and again after it, so its Ensures are all the
// caller learns. So a requirement moves up the calls to the code that
// reads the input. The methods with contracts in the specs' assembly are
// proved, and every one a proof called: a proof that relied on a contract
// which isn't proved isn't proved either. Memory after such a call is
// anything (but what its Ensures say), unless its IL and everything it
// calls write none. Contract.Assert is checked, Assume assumed; object
// invariants ([ContractInvariantMethod] + Contract.Invariant) as InvariantOf
// says; Contract.ForAll and Exists (over an int range) as ForAll says;
// the rest are refused.
//
// So a contract replaces a method's body for everything that calls it:
// adding one to a zerocore method that proofs already call (through
// BinaryPrimitives, Base64) leaves them only its promises. Give it the
// Ensures its callers need (often the exact result: Result == ...), and run
// check.sh again.
//
// Arrays of numbers are kept as spans are: a region of their own and a
// length, an argument any length; ldelem and stelem are checked against it,
// new T[n] against a negative n.
//
// Null: an array or object argument may be null, so using one (a field,
// its length, an element, a call on it) fails "... of null" unless the code
// or a Requires rules it out (`o != null`, `o is null`); the path that
// checked goes on knowing. A null array made a span is an empty one. In
// an F# assembly, arguments of F# types aren't null (F# can't make them so
// but with Unchecked.defaultof), but for [<AllowNullLiteral>] classes;
// arrays may be (F# passes null arrays too). `this` is never null.
//
// Inputs that can be one another: a caller may pass one object twice (or
// an object as its base type), one array twice, or spans over the same
// memory. A spec is proved once for each way they can coincide (the inputs
// of a block are one object, one array, or spans at any offsets in one
// memory), and a counterexample says which way it was ("when b is a").
// Spans and arrays only read are taken as separate: two memories give every
// value one could. [SeparateInputs] on a spec takes them as separate also
// when it writes: for an API that requires it (Base64); a call to a method
// with a contract and that mark must pass separate spans.
//
// Structs and classes (records too, C#'s and F#'s) whose fields hold
// numbers, bools, chars, enums and structs of those: a struct's value is
// its bytes as one bit-vector, an object is memory of its own with its
// fields one after another (new runs its constructor there). An argument
// of a class type is any object, or null (see Null above). A counterexample
// shows each field, and an enum by its name.
//
// Objects that hold objects: a class's field of a class type holds the
// object's id (0 for null). A reference read from one is null, an object
// already modelled that can be of the field's type (an input, one read
// before, one the spec made and stored), or one not seen yet: a new one of
// each type it can be, at most PoolLimit of a type; a path that needs one
// more fails ("reaches more Link objects than the 4 modelled"), so a spec
// that walks a list it is given (which may also go round in a circle)
// fails. A use that needs to know which object it is (a field, a type
// test, a virtual call) splits the path, one per object. A counterexample
// names them: `a = { Next = Link#1 }, Link#1 = { Next = a }`.
//
// Types: a hierarchy is closed when only its own assembly can derive from
// it (a C# 15 `closed class`, one not visible outside it, or one with no
// public or protected constructor), and a sealed class is one of one. An argument or a field of
// a closed type is an object of one of its classes that aren't abstract
// (or null), so isinst, castclass and a virtual call know the answer: the
// override of the object's own type runs, a cast that can fail fails
// ("casts a Rect to Square"). Of an open type the object may be of a type
// derived from it that isn't read: a type test or a virtual call that
// depends on that is skipped.
//
// Unions: C# 15's `union U(A, B)` is a struct whose object field holds one
// of its cases (box makes a struct case an object, unbox.any reads it
// back), so that field is typed as the union: one of the cases, or null. An
// F# union is a closed hierarchy. A static constructor that only stores
// numbers and new objects in its own type's statics (F#'s, for the cases
// without fields) runs once before the spec: its objects are there before
// the spec ran, and a class only such constructors make has just those
// objects. An object there before the spec holds in its readonly fields
// what one of its constructors stores (an F# case its Tag).
//
// What it doesn't do: fields holding strings or arrays, arrays of
// anything but numbers, static fields holding objects (but those above),
// generic types (but Span<T>). A spec that reaches one is reported as skipped, with what
// stopped it.
//
// Usage: see Cli.cs. Exit code 1 if a spec fails or is skipped, 2 if the
// command line is wrong.

using System.Collections.Immutable;
using System.Diagnostics;
using System.Runtime.InteropServices;
using System.Numerics;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using System.Text;
using System.Text.Json;

if (args is ["rules-engine", ..])
    return RulesEngineCheck.Run(args[1..]);

if (args is ["--replay-worker"])
    return CounterexampleReplay.Worker();

#if !PROVE_ENGINE_ONLY
if (args is ["example", ..])
    return LessonRunner.Run(args[1..]);

if (args is ["annotations", ..])
{
    if (args.Length is < 2 or > 3 || args[1] is not ("fsharp" or "csharp"))
    {
        Console.Error.WriteLine("usage: dotnet prove annotations <fsharp|csharp> [output-file]");
        return 2;
    }
    string file = args[1] == "fsharp" ? "Prove.fs" : "Prove.cs";
    try
    {
        string path = Path.GetFullPath(args.Length == 3 ? args[2] : file);
        using var input = typeof(ProofServer).Assembly.GetManifestResourceStream(file)!;
        using var output = new FileStream(path, FileMode.CreateNew, FileAccess.Write);
        input.CopyTo(output);
        Console.WriteLine(path);
        return 0;
    }
    catch (Exception ex) when (ex is IOException or UnauthorizedAccessException or ArgumentException)
    {
        Console.Error.WriteLine(ex.Message);
        return 2;
    }
}

if (args is ["skill"])
{
    var directory = Path.Combine(AppContext.BaseDirectory, "skills", "dotnet-prove");
    if (!File.Exists(Path.Combine(directory, "SKILL.md")))
    {
        Console.Error.WriteLine($"Missing agent skill in {directory}");
        return 2;
    }
    Console.WriteLine(directory);
    return 0;
}

if (args is ["mcp", ..])
    return ProofServer.RunAsync(args[1..]).GetAwaiter().GetResult();

if (args is ["export", ..])
    return ProofExport.Export.Run(args[1..]);
#endif

if (Cli.Parse(args) is not { } options)
    return 2;

string z3 = options.Z3;
// Count from the start of the process, so that loading the assemblies is included.
using var deadline = new CancellationTokenSource();
if (options.BudgetMs is int budgetMs)
    deadline.CancelAfter((int)Math.Max(1, budgetMs - (DateTime.Now - Process.GetCurrentProcess().StartTime).TotalMilliseconds));
List<Module> modules;
ShimInfo[] shims;
World world;
try
{
    modules = options.Assemblies.Select(p => new Module(p)).ToList();
    shims = Shim.Bind(modules, options.Shims);
    world = new World(modules)
    {
        Cache = SolverCache.Open(z3, typeof(World).Assembly.ManifestModule.ModuleVersionId),
        ObjectLimit = options.ObjectLimit,
        Opaque = options.Opaque
    };
}
catch (Exception e) when (options.Shims.Count > 0 && e is ArgumentException or IOException or UnauthorizedAccessException)
{
    Cli.Error("Invalid shim configuration: " + e.Message);
    return 2;
}
catch (BadImageFormatException e)
{
    Cli.Error("Invalid IL: " + e.Message);
    return 2;
}
string assumptions = shims.Length == 0 ? "" : " (assuming " + string.Join(", ",
    shims.Select(s => $"{s.assembly} {s.version} = {s.model}")) + ")";
if (shims.Length != 0 && options.Msbuild)
    Console.WriteLine("prove: warning PROVE010: Conditional on proof shims" + assumptions);
Module specs = world.Specs;
if (options.FSharpPurity && specs.IsFSharp) specs.EnableFSharpPurity();
string? only = options.Only;
// ZeroCSharp.Sdk's .NET target compiles the SDK library sources into the
// user's assembly. Treat those methods like a referenced library in the
// editor. Contracts relied on by application proofs are still checked below.
string? zeroDotnetDir = options.Msbuild ? Environment.GetEnvironmentVariable("DOTNETPROVE_ZERO_DOTNET_DIR") : null;
// The editor clears inherited Zero settings with an empty value for ordinary
// .NET projects. Keep those tasks on the same managed path as the CLI.
if (zeroDotnetDir == "") zeroDotnetDir = null;

world.ZeroPromotionOom = options.ZeroPromotionOom;
world.ZeroDotnetDirectory = zeroDotnetDir;
world.ZeroTargets = options.Msbuild ? Environment.GetEnvironmentVariable("DOTNETPROVE_ZERO_TARGETS") : null;
int failures = 0, ran = 0;
var probe = new Proof(world, 64);
try { probe.BindTrust(options.TrustFile); }
catch (Exception e) when (e is Unsupported or BadImageFormatException or JsonException or IOException or UnauthorizedAccessException)
{
    Cli.Error("Invalid trust policy: " + e.Message);
    return 2;
}
try { probe.BindInterfaces(); probe.BindReceiverContracts(); }
catch (Exception e) when (e is Unsupported or BadImageFormatException)
{
    Cli.Error("Cannot bind interface contracts: " + e.Message);
    return 2;
}
if (options.WorkflowFile is { } workflowFile)
    return probe.ReportWorkflow(workflowFile, options, deadline.Token);
if (options.Mutate || options.MutateContracts)
    return probe.AnalyzeMutations(options, deadline.Token);
// Select these methods even without a contract. A proof relying on their
// objects must also check them when --only selects just the consumer.
var initializers = new Dictionary<string, HashSet<MethodRef>>();
var writers = new Dictionary<string, HashSet<MethodRef>>();
var boundaries = new HashSet<MethodDefinitionHandle>();
var unknownWriters = new HashSet<MethodRef>();
// Captured writers are implicit obligations only for object invariants.
// InvariantOf can find the declaration in any assembly in this world.
bool hasInvariants = modules.Any(m => m.R.MethodDefinitions.Any(h => m.HasAttribute(h, "ContractInvariantMethodAttribute")));
foreach (var h in specs.R.MethodDefinitions)
{
    var method = world.Resolve(specs, h).RequireDefinition();
    void Register(Dictionary<string, HashSet<MethodRef>> checks, string type, bool always = true)
    {
        if (!checks.TryGetValue(type, out var set)) checks[type] = set = new();
        set.Add(method);
        if (always) boundaries.Add(h);
    }
    try
    {
        if (probe.ChecksInitialization(method, out bool requested))
            Register(initializers, specs.TypeName(specs.R.GetMethodDefinition(h).GetDeclaringType()), requested);
        if (hasInvariants)
        {
            foreach (var type in probe.CapturedWriters(method, out _)) Register(writers, type);
            foreach (var type in probe.ExceptionWriters(method)) Register(writers, type);
        }
    }
    catch (Unsupported)
    {
        // No complete target set. Schedule this method whenever a proof
        // uses an invariant, even when only the consumer was requested.
        unknownWriters.Add(method);
        boundaries.Add(h);
    }
}
var inherited = new Dictionary<MethodRef, List<string>>();
if (hasInvariants)
    foreach (var (method, receiver) in probe.InheritedWriters(specs))
    {
        if (!inherited.TryGetValue(method, out var receivers)) inherited[method] = receivers = [];
        receivers.Add(receiver);
        if (!writers.TryGetValue(receiver, out var set)) writers[receiver] = set = [];
        set.Add(method);
    }
foreach (var (method, implementations) in world.Implementations)
{
    string owner = method.M.TypeName(method.M.R.GetMethodDefinition(method.H).GetDeclaringType());
    foreach (string receiver in implementations.Keys)
    {
        if (receiver == owner) continue;
        if (!inherited.TryGetValue(method, out var receivers)) inherited[method] = receivers = [];
        if (!receivers.Contains(receiver)) receivers.Add(receiver);
    }
}
var widths = options.Widths.Distinct().ToArray();
// Methods by MethodRef (assembly and handle), not by name: two assemblies
// may define one helper's name, and a proof of one isn't of the other.
// Per entry of done: each problem and where it is (--report msbuild).
bool editor = options.Msbuild && Environment.GetEnvironmentVariable("DOTNETPROVE_EDITOR") == "1";
if (editor) world.Editor = new(specs);
CoverageIndex? editorPoints = null;
CoverageSummary? coverageSummary = null;
CoverageBaseline? baseline = null;
if (options.Coverage || editor && !options.Suggest && Environment.GetEnvironmentVariable("DOTNETPROVE_LINE_COVERAGE") == "1")
{
    Module target = specs;
    if (options.CoverageAssembly is { } name)
    {
        var matches = world.Modules.Where(m => m.Name == name).ToArray();
        if (matches.Length != 1)
        {
            Cli.Error($"Expected one loaded coverage assembly named {name}, found {matches.Length}.");
            return 2;
        }
        target = matches[0];
    }
    if (options.WithMutations && target != specs)
    {
        Cli.Error("--with-mutations measures the assembly containing the specs.");
        return 2;
    }
    editorPoints = new(target, widths, probe);
    try
    {
        if (options.Baseline != null) baseline = CoverageBaseline.Read(options.Baseline, target.Name, options);
        if (options.Diff != null) editorPoints.SelectChanges(options.Diff);
    }
    catch (Exception e) when (e is IOException or ArgumentException or UnauthorizedAccessException or JsonException or System.ComponentModel.Win32Exception)
    {
        Cli.Error("Coverage setup: " + e.Message);
        return 2;
    }
    if (editor) Console.WriteLine("PROVE_COVERAGE " + JsonSerializer.Serialize(editorPoints.EditorReport()));
}
var callers = options.CheckCallers ? probe.RequiresCallers(specs) : null;
var done = new List<ProofResult>();
var pending = new List<(Module Module, MethodDefinitionHandle Handle, int Width)>();
ProofResult ProveMethod(Module m, MethodDefinitionHandle h, int width, Solver solver,
    HashSet<MethodRef>? peers = null, ProofResult? previous = null, Trial trial = Trial.None, bool skipDeterminism = false, BodyRetry? retry = null)
{
    var id = world.Resolve(m, h).RequireDefinition();
    bool mustFail = m.Attribute(h, "ProveFailsAttribute", out string? reason);
    bool infer = !m.IsContractWitness(h) && OutcomePolicy.Infer(options.Infer, trial == Trial.Contracts, mustFail, m == specs);
    var sw = Stopwatch.StartNew();
    if (!skipDeterminism)
        solver.Profile = previous?.Profile?.NextPass() ?? new();
    var profile = solver.Profile;
    string result;
    // Once for each way its inputs can be one another (the same object
    // twice, spans over one memory): proved only if every way is. The first
    // way that fails is the answer, named. Repeat for any subclass that
    // adds an invariant or implements an interface with this method.
    var intrinsics = new SortedSet<string>(StringComparer.Ordinal);
    var proof = new Proof(world, width) { RecursivePeers = peers, Intrinsics = intrinsics };
    var relies = new HashSet<MethodRef>();
    var reachedWitnesses = new HashSet<MethodRef>();
    var reachedCallChecks = new HashSet<int>();
    var determinate = new HashSet<MethodRef>();
    var opaque = new OpaqueUses();
    var assumed = new TrustedAssumes();
    var checkedReceivers = new HashSet<string>();
    var uncheckedReceivers = new HashSet<string>();
    var contractWarnings = new HashSet<ProofDiagnostic>();
    var checks = new HashSet<MethodRef>();
    int? bounded = null;
    var coverage = new ProofCoverage();
    HashSet<int>? reached = editorPoints != null && (m == specs || m == editorPoints.Target) && !mustFail && trial == Trial.None ? [] : null;
    HashSet<int>? undecided = reached != null ? [] : null;
    HashSet<int>? analyzed = null;
    bool scopeFailure = false;
    HashSet<string>? thrown = trial == Trial.Throws ? new(StringComparer.Ordinal) : null;
    // Closures and local functions with checked calls that this proof covers.
    var unvisited = trial == Trial.None && callers?.GetValueOrDefault(id) is { } check ? check.Generated.ToHashSet() : [];
    List<ProofDiagnostic> diagnostics = [];
    try
    {
        result = "proved";
        inherited.TryGetValue(id, out var receivers);
        for (int r = -1; r < (receivers?.Count ?? 0) && result == "proved"; r++)
        for ((int c, Proof? sharedModel) = (0, null); c < proof.AliasCases && result == "proved"; c++)
        {
            if (sharedModel != null)
                proof = sharedModel.SharedObjectCase(c);
            else if (r >= 0 || c > 0)
                proof = new Proof(world, width) { AliasCase = c, RecursivePeers = peers, Intrinsics = intrinsics };
            // Inductive workflows also interpret instructions during Check.
            Proof? interpreted = null;
            string Run(Proof candidate)
            {
                candidate.Retry = retry;
                if (reached != null) candidate.EditorPoints = editorPoints;
                candidate.Explain = OutcomePolicy.Explain(trial != Trial.None, editor, options.Json, mustFail, m == specs);
                using (profile?.Measure(CheckProfile.Phase.Symbolic))
                    candidate.RunSpec(m, h, solver, infer && Proof.CanInfer(m, h, trial == Trial.Contracts), trial,
                        r < 0 ? null : receivers![r], skipDeterminism, caller: callers?.GetValueOrDefault(id));
                if (candidate == proof) interpreted = candidate;
                return candidate.Check(options);
            }
            void CollectDependencies()
            {
                opaque.Include(proof.OpaqueCalls);
                relies.UnionWith(proof.Relies);
                determinate.UnionWith(proof.DeterminateCalls);
                contractWarnings.UnionWith(proof.ContractWarnings);
                checks.UnionWith(proof.InterfaceChecks);
                checkedReceivers.UnionWith(proof.CheckedReceivers);
                uncheckedReceivers.UnionWith(proof.UncheckedReceivers);
                checkedReceivers.ExceptWith(uncheckedReceivers);
                foreach (string type in proof.AssumesInitialized)
                    if (initializers.TryGetValue(type, out var constructors)) checks.UnionWith(constructors);
                if (proof.AssumesInvariant.Count != 0) checks.UnionWith(unknownWriters);
                foreach (string type in proof.AssumesInvariant)
                    if (writers.TryGetValue(type, out var callbacks)) checks.UnionWith(callbacks);
                if (proof.Bound is int b)
                    bounded = OutcomePolicy.Bound(bounded.GetValueOrDefault(), bounded.HasValue, b);
            }
            string RunWithPruning()
            {
                while (true)
                {
                    try { return Run(proof); }
                    catch (Unsupported e) when (proof.RefineWriter(e) is { } refined)
                    {
                        proof = refined;
                    }
                    catch (Unsupported e) when (proof.DropItemFacts(e) is { } simpler)
                    {
                        proof = simpler;
                    }
                    catch (Unsupported) when (!proof.PruneCalls &&
                        (proof.DeferredOpaquePath || (interpreted != proof && proof.HasSymbolicAssumption)))
                    {
                        // Restart before pruning. An unsupported instruction
                        // may have left a partially evaluated frame or constraints.
                        proof = proof.RetryWithPruning();
                    }
                }
            }
            try
            {
                if (trial == Trial.None && !infer)
                    proof.ShortInputRun = proof.QueueReplay = Run;
                try { result = RunWithPruning(); }
                catch (Unsupported) when (proof.RetryQueueCounts() is { } counts)
                {
                    proof = counts;
                    result = RunWithPruning();
                }
                catch (Unsupported e) when (trial == Trial.None && !infer && proof.RetryWithSharedObjects(e) is { } shared)
                {
                    // Keep the first reason if this model can't express the code either.
                    var original = proof;
                    try
                    {
                        // This model numbers its aliasing cases differently.
                        // Check all of them in it, starting from the first.
                        sharedModel = shared;
                        c = 0;
                        proof = shared.SharedObjectCase(c);
                        proof.ShortInputRun = proof.QueueReplay = Run;
                        result = RunWithPruning();
                    }
                    catch (Unsupported second)
                    {
                        // Needing this model isn't a reason by itself.
                        if (e.Message == Proof.RowList) throw new Unsupported(second.Message);
                        proof = original;
                        throw e;
                    }
                }
                if (result != "proved" && proof.RetryInferredResult(Run) is { } confirmed)
                    (proof, result) = confirmed;
                if (proof.OpaqueHistoryRetry() is { } replay)
                {
                    opaque.Include(proof.OpaqueCalls);
                    proof = replay;
                    result = RunWithPruning();
                }
                if (proof.SafetyAfterWitness() is { } safety)
                {
                    CollectDependencies();
                    proof = safety;
                    // Safety can refute the workflow even after an inconclusive
                    // candidate. Proving safety alone cannot settle reachability.
                    string safetyResult = RunWithPruning();
                    if (safetyResult != "proved") result = safetyResult;
                }
            }
            catch (Proof.ShortInputWitness witness)
            {
                (proof, result) = (witness.Proof, witness.Result);
            }
            catch (Unsupported error)
            {
                var sample = trial == Trial.None && !infer ? proof.WriterCounterexample(error, Run) : null;
                if ((sample ?? proof.ConfirmInferredFailure(Run)) is not { } confirmed) throw;
                (proof, result) = confirmed;
            }
            if (result == "proved")
            {
                proof.CheckCoverage(coverage, r);
                if (reached != null)
                {
                    proof.CollectPoints(reached, undecided);
                    if (proof.ScopePoints is { Count: > 0 } points)
                        (analyzed ??= []).UnionWith(points);
                }
                proof.CollectAssumes(assumed);
                proof.CollectWitnessUses(reachedWitnesses, reachedCallChecks);
                if (thrown != null) proof.CollectThrows(thrown);
                unvisited.ExceptWith(proof.Interpreted);
            }
            else if (proof.Refuted)
                proof.CollectAssumes(assumed, runtimeOnly: true);
            CollectDependencies();
            if (result != "proved" && proof.AliasNote is string note)
                result += $" (when {note})";
        }
        if (result == "proved")
        {
            diagnostics = coverage.Diagnostics();
            if (proof.CoverageMethod is { } site)
                diagnostics = diagnostics.ConvertAll(d => d with { Site = site });
            diagnostics.AddRange(assumed.Diagnostics());
            if (diagnostics.FirstOrDefault(d => d.IsError) is { } issue)
                result = issue.Message;
        }
        if (result == "proved" && !mustFail && unvisited.Count != 0)
            result = "skipped: did not run " + string.Join(", ", unvisited.Select(g => g.Key[..g.Key.IndexOf('(')]).Order(StringComparer.Ordinal))
                + ", which calls a method with a Requires";
        if (result == "proved") proof.CheckScopedContracts(reachedWitnesses, reachedCallChecks);
        if (result == "proved" && bounded is int bound)
            result = $"proved for spans up to {bound} items";
    }
    catch (SolverFailure e)
    {
        // Discard partial findings, including any earlier expected failure.
        return new(m.R.GetString(m.R.GetMethodDefinition(h).Name), width, id, mustFail, reason, false,
            e.Message, [], [], sw.ElapsedMilliseconds, [], null, [], null, [], null)
            { Profile = profile, SolverUnknown = e.Unknown };
    }
    catch (PossibleEscape e)
    {
        // A conservative dataflow finding has no concrete solver witness.
        scopeFailure = true;
        result = e.Message;
    }
    catch (Unsupported e)
    {
        result = "skipped: " + e.Message + (proof.AliasNote is string note ? $" (when {note})" : "");
    }
    catch (OperationCanceledException) when (deadline.IsCancellationRequested)
    {
        if (profile != null) profile.BudgetExpired = true;
        result = $"skipped: the {options.BudgetMs} ms --budget ended before this check finished";
    }
    catch (Exception e) when (e is not (OperationCanceledException or OutOfMemoryException or
        System.ComponentModel.Win32Exception or IOException))
    {
        // Discard the interrupted proof, including any partial counterexample.
        // An internal error must fail even a spec expecting a skip or refutation.
        return new(m.R.GetString(m.R.GetMethodDefinition(h).Name), width, id, false, null, false,
            $"skipped: internal prover error ({e.GetType().Name}): {e.Message}",
            [], [], sw.ElapsedMilliseconds, [], null, [], null, [], null) { Profile = profile };
    }
    // A skipped comparison says nothing about the contract. Start over
    // with fresh proof state for every alias case, including all the usual
    // dependency, assumption, vacuity and recursive checks.
    if (proof.CheckingDeterministicContract && result.StartsWith("skipped: ", StringComparison.Ordinal)
        && !deadline.IsCancellationRequested)
    {
        long spent = sw.ElapsedMilliseconds;
        var contract = ProveMethod(m, h, width, solver, peers, previous, trial, skipDeterminism: true);
        return contract with { DeterminismSkip = result, Ms = spent + contract.Ms };
    }
    // An unsupported instruction can interrupt a trial after an opaque
    // call but before its dependencies were collected.
    opaque.Include(proof.OpaqueCalls);
    contractWarnings.UnionWith(proof.ContractWarnings);
    diagnostics.AddRange(contractWarnings);
    string name = m.R.GetString(m.R.GetMethodDefinition(h).Name);
    var suggested = ProofRules.CanInfer(infer, result, proof.Refuted, proof.Found.Any(f => f.Answer == "unknown"))
        ? proof.SuggestContracts(result == "proved", !options.Suggest || options.SuggestNullChecks) : null;
    long elapsed = sw.ElapsedMilliseconds;
    checks.Remove(id);
    if (previous != null)
    {
        // A second run must not introduce an unchecked dependency.
        if (OutcomePolicy.ChangedDependencies(result, relies.SetEquals(previous.Relies), checks.SetEquals(previous.Boundaries)))
            result = "skipped: recursive contract dependencies changed";
        elapsed += previous.Ms;
    }
    return new(name, width, id, mustFail, reason, proof.Refuted, result, relies, checks, elapsed, proof.Replays, proof.Explanations, diagnostics, suggested,
        result.StartsWith("proved") ? [] : proof.Found.Select(x =>
            proof.AliasNote is string why ? x with { Text = $"{x.Text} (when {why})" } : x).ToList(), proof.Concurrency, thrown)
        { Reached = reached, UndecidedPoints = undecided, Analyzed = analyzed, ScopeFailure = scopeFailure,
          Intrinsics = intrinsics, DeterminateCalls = determinate, Profile = profile, InferredBounds = proof.InferredBounds, OpaqueCalls = opaque, Trusted = relies.Where(r => r.M.IsContractWitness(r.H)).ToHashSet(), Assumed = assumed.Own, HiddenAssumes = assumed.Hidden, ReachWitness = proof.ReachWitness, ReleaseOpen = proof.ReleaseOpen, CheckedReceivers = checkedReceivers, UncheckedReceivers = uncheckedReceivers };
}
// A failing summary can admit an outcome its implementation never
// produces. Run a fresh proof, with its own deadline and solver, before
// making that distinction. Never turn an incomplete retry into a verdict.
ProofResult CheckCaller(ProofResult original)
{
    if (!original.Refuted || original.MustFail || original.HasUnknown || original.Relies.Count == 0 ||
        original.Conditional || original.DeterminismSkip != null || original.Concurrency != null ||
        options.Suggest || options.Infer || shims.Length != 0 || deadline.IsCancellationRequested)
        return original;
    // A more precise result can settle a return value or a postcondition.
    // Never replace a failed call boundary or safety check with a hint.
    if (original.Found.Count == 0 || original.Found.Any(problem =>
            problem.Failure != "returns false" &&
            problem.Failure?.StartsWith("breaks its Ensures", StringComparison.Ordinal) != true))
        return original;
    var retry = new BodyRetry(original.Relies);
    using var limit = CancellationTokenSource.CreateLinkedTokenSource(deadline.Token);
    limit.CancelAfter(TimeSpan.FromSeconds(2));
    using var solver = new Solver(options) { Budget = limit.Token };
    ProofResult check;
    try { check = ProveMethod(original.Ref.M, original.Ref.H, original.Width, solver, retry: retry); }
    catch (OperationCanceledException) when (limit.IsCancellationRequested) { return original; }
    if (limit.IsCancellationRequested || check.ReportedResult != "proved" || check.Conditional ||
        check.Relies.Count != 0 || check.Boundaries.Count != 0 || retry.Used.Count == 0)
        return original;
    return (options.UseBodies ? check : original) with
    {
        BodyMethods = retry.Used.Select(m => m.Key).Order(StringComparer.Ordinal).ToArray(),
        // A model of the summary is no longer a program counterexample.
        Found = [], Replays = [], Explanations = null,
        Ms = original.Ms + check.Ms
    };
}

// Show each result as soon as it is final. Reports keep discovery order, so
// a finished check may wait for an earlier one. JSON stays one document: its
// checks come first, and the totals follow at the end.
var order = new List<(MethodRef Ref, int Width)>();
var held = new Dictionary<(MethodRef, int), ProofResult>();
var shown = new List<(string Message, bool Ok)>();
int jsonChecks = 0;
bool stopped = false, reporting = false;
Action<ProofResult>? live = editor || ProofProgress.HasJournal ? null : ShowLive;
using var progress = ProofProgress.Open(live);
void ShowLive(ProofResult result)
{
    if (stopped) return;
    held[(result.Ref, result.Width)] = result;
    // Suggestions and coverage evidence depend on the final results.
    // Keep completed checks for interruption without printing them twice.
    if (options.Suggest || options.Infer || options.Coverage) return;
    while (shown.Count < order.Count && held.Remove(order[shown.Count], out var next))
    {
        var (message, ok) = DescribeCheck(next);
        if (!Unremarkable(next, ok)) Show(next, message, ok, null);
        shown.Add((message, ok));
    }
}
// When told to stop, still print the finished checks that wait, and close
// the JSON. The default action then ends the process.
void ShowHeld()
{
    if (stopped || reporting) return;
    stopped = true;
    foreach (var check in order)
    {
        if (!held.Remove(check, out var result)) continue;
        var (message, ok) = DescribeCheck(result);
        if (!Unremarkable(result, ok)) Show(result, message, ok, null);
    }
    if (options.Json)
        EndJson(new { expectationsMet = false, partial = true, error = "The run was stopped before every check finished." });
}
// Nobody may be reading the output. That must not keep the process alive.
void StopReport(PosixSignalContext signal)
{
    var writer = new Thread(() => progress?.Locked(ShowHeld)) { IsBackground = true };
    writer.Start();
    writer.Join(TimeSpan.FromSeconds(2));
}
using var interrupted = live == null ? null : PosixSignalRegistration.Create(PosixSignal.SIGINT, StopReport);
using var terminated = live == null ? null : PosixSignalRegistration.Create(PosixSignal.SIGTERM, StopReport);
void EndJson(object totals)
{
    string coverage = coverageSummary == null ? "" : "\"lineCoverage\":" + JsonSerializer.Serialize(editorPoints!.Report(coverageSummary)) + ",";
    Console.WriteLine((jsonChecks == 0 ? "{\"checks\":[" : "") + "]," + coverage + JsonSerializer.Serialize(totals)[1..]);
}
var discovery = options.Json && options.Suggest ? new DiscoveryReport(widths) : null;
// The path names a file, but it may be for another processor or no program at
// all. Nothing was proved, so say why and still close the JSON document.
int SolverFailed(System.ComponentModel.Win32Exception e)
{
    progress?.Locked(() => reporting = !stopped);
    if (stopped) return 1;
    string error = $"{z3} can't be run: {e.Message}";
    Cli.Error(error);
    if (options.Json) EndJson(new { expectationsMet = false, partial = true, error });
    return 2;
}
int examined = 0;
bool foundName = false;
if (options.Suggest)
    try
    {
        (examined, foundName) = probe.Discover(specs, options with { Widths = widths }, editor, zeroDotnetDir,
            (h, w, s, trial) => ProveMethod(specs, h, w, s, trial: trial), discovery);
    }
    catch (System.ComponentModel.Win32Exception e) { return SolverFailed(e); }
// Include methods that must preserve an invariant even without an
// explicit contract. If discovery fails, report the method as skipped.
bool HasContract(MethodDefinitionHandle h)
{
    try
    {
        var method = world.Resolve(specs, h).RequireDefinition();
        return probe.Contracts(method).Has || probe.KeepsPrivately(method) || probe.ChecksArguments(method);
    }
    catch (Unsupported) { return true; }
}
// The methods of the specs made into functions (ldftn: a method group, a
// local function): any code may call those.
var functions = world.FunctionTargetsOf(specs);
// Only one callable from outside, or a lambda's or closure's body, or a
// method made into a function (any code may call the function it becomes): a caller in the assembly runs
// it inline and checks the `new` with what it knows. One that can't be
// read isn't a factory anyone relies on.
bool MakesChecked(MethodDefinitionHandle h)
{
    try
    {
        var method = world.Resolve(specs, h).RequireDefinition();
        return (Proof.CallableOutside(method) || Proof.FunctionBody(method) || functions.Contains(h)) && probe.MakesCheckedObject(method);
    }
    catch (Unsupported) { return false; }
}
foreach (MethodDefinitionHandle h in specs.R.MethodDefinitions)
{
    var implementation = world.Resolve(specs, h).RequireDefinition();
    if (world.Templates.Contains(implementation)) continue;
    // An explicit proof annotation, a method stating a contract, and
    // any callable from outside that makes an object whose invariant is
    // checked at `new` (a factory without a contract: no caller outside
    // the assembly checks it).
    if (!specs.HasAttribute(h, "ProveFailsAttribute") && !specs.HasAttribute(h, "ProveAttribute")
        && !specs.HasAttribute(h, "DecisionTableAttribute") && !specs.HasAttribute(h, "AggregateAttribute")
        && !specs.HasAttribute(h, "StateMachineAttribute") && !specs.HasAttribute(h, "ReachableAttribute")
        && !specs.HasAttribute(h, "InvariantAttribute")
        && !specs.HasAttribute(h, "ConcurrentProveAttribute") && !specs.HasAttribute(h, "NoThrowAttribute")
        && !specs.HasAttribute(h, "MustThrowAttribute") && !specs.HasAttribute(h, "ThrowsAttribute")
        && !specs.HasAttribute(h, "NoAllocAttribute") && !specs.HasAttribute(h, "NoOverflowAttribute")
        && !specs.HasAttribute(h, "EquivalentToAttribute") && !specs.HasAttribute(h, "DeterministicAttribute") && !specs.IsContractWitness(h)
        && !world.ReceiverChecks.Contains(implementation)
        && !boundaries.Contains(h) && !specs.HasOwnership(h) && !specs.HasAttribute(h, "NoEscapeAttribute") && !specs.RequiresPurity(h)
        && !inherited.ContainsKey(implementation) && !world.Implementations.ContainsKey(implementation) && !HasContract(h) && !MakesChecked(h))
    {
        // Enabling caller checks must not relax an independent obligation
        // such as NoThrow on a method that happens to call a contract.
        if (callers != null && callers.TryGetValue(implementation, out var caller))
            callers[implementation] = caller with { CallerOnly = true };
        else if (!(options.Infer && Proof.CanInfer(specs, h))) continue;
    }
    if (only is { Length: > 0 } && specs.R.GetString(specs.R.GetMethodDefinition(h).Name) != only
        && !(world.Implementations.TryGetValue(implementation, out var rules)
            && rules.Values.SelectMany(rs => rs).Any(r => r.Slot.M.R.GetString(r.Slot.M.R.GetMethodDefinition(r.Slot.H).Name) == only)))
        continue;
    if (!string.IsNullOrEmpty(zeroDotnetDir) && Path.EndsInDirectorySeparator(zeroDotnetDir)
        && specs.IsZeroLibraryMethod(h, zeroDotnetDir))
        continue;
    ran++;
    foreach (int width in widths)
        pending.Add((specs, h, width));
}

// Alias cases stay together. Workers only write their own result slots.
// Publish each wave in discovery order before scheduling its dependencies.
// Replay executes user code, so preserve the original serial order there.
(object Check, bool Hidden) DescribeProgress(ProofResult result)
{
    var (message, ok) = DescribeCheck(result);
    return (JsonReport.Check(result, message, ok, null, shims.Length != 0 || result.Conditional, world),
        Unremarkable(result, ok));
}
// Callers need these checks, but the reader did not write the constructor.
// Report one only when it says something: a failure or an assumption.
bool Unremarkable(ProofResult d, bool ok) => ok && !editor && d.Result == "proved" && !d.MustFail && !d.Conditional && only != ".ctor"
    && d.Diagnostics.Count == 0 && d.Name == ".ctor" && d.Ref.M.GeneratedConstructor(d.Ref.H) && !(d.Ref.M == specs && HasContract(d.Ref.H));
var scheduled = pending.ToHashSet();
while (pending.Count > 0)
{
    foreach (var (m, h, width) in pending) order.Add((world.Resolve(m, h).RequireDefinition(), width));
    var results = new ProofResult[pending.Count];
    int next = -1;
    int workers = ProofRules.WorkerCount(options.Jobs, pending.Count, options.Replay);
    try
    {
        Parallel.For(0, workers, _ =>
        {
            using var solver = new Solver(options) { Budget = deadline.Token };
            int i;
            while ((i = Interlocked.Increment(ref next)) < pending.Count)
            {
                var (m, h, width) = pending[i];
                progress?.Write(world.Resolve(m, h).RequireDefinition(), width);
                var result = results[i] = CheckCaller(ProveMethod(m, h, width, solver));
                progress?.Finish(result, DescribeProgress);
            }
        });
    }
    catch (AggregateException e) when (e.Flatten().InnerExceptions.All(x => x is System.ComponentModel.Win32Exception))
    {
        return SolverFailed((System.ComponentModel.Win32Exception)e.Flatten().InnerExceptions[0]);
    }
    done.AddRange(results);
    pending.Clear();
    foreach (var result in results)
        foreach (var r in result.Relies.Union(result.Boundaries))
            if (scheduled.Add((r.M, r.H, result.Width)))
                pending.Add((r.M, r.H, result.Width));
}
// Only the executed calls tell us which contracts depend on one another
// (including calls through inline helpers and virtual dispatch). Recheck
// the edges that close cycles, independently for each native width.
foreach (int width in widths)
{
    using var solver = new Solver(options) { Budget = deadline.Token };
    var graph = done.Where(d => d.Width == width).ToDictionary(d => d.Ref, d => d.Relies);
    var rechecks = new Dictionary<MethodRef, HashSet<MethodRef>>();
    foreach (var d in done)
    {
        if (!OutcomePolicy.VerifiedAt(width, d.Width, d.Result)) continue;
        var peers = Proof.RecursiveCallees(graph, d.Ref);
        if (peers.Count != 0) rechecks.Add(d.Ref, peers);
    }
    if (rechecks.Count == 0) continue;
    var waiting = progress?.Pending(width);
    for (int i = 0; i < done.Count; i++)
    {
        var d = done[i];
        if (d.Width != width || !rechecks.Remove(d.Ref, out var peers)) continue;
        progress?.Write(d.Ref, width);
        done[i] = ProveMethod(d.Ref.M, d.Ref.H, width, solver, peers, d);
        progress?.FinishRecheck(done[i], done, waiting!, rechecks.ContainsKey, ResolveDependencies, DescribeProgress);
    }
}
world.Cache?.Save();
ResolveDependencies(done);
// A proof that called a method with a contract took that contract on
// trust: it holds only if the method keeps it. A method whose contract
// failed or was skipped makes everything that relied on it unproved,
// through any chain of callers.
static void ResolveDependencies(List<ProofResult> done)
{
    for (bool changed = true; changed;)
    {
        changed = false;
        for (int i = 0; i < done.Count; i++)
        {
            var d = done[i];
            var possible = d.WithoutTrustedAssumes();
            if (possible != d)
            {
                done[i] = possible;
                changed = true;
                continue;
            }
            // A counterexample can rely on a conditional contract too.
            if (d.Relies.Count == 0 && d.Boundaries.Count == 0) continue;
            foreach (var dependency in done.Where(o => o.Width == d.Width &&
                (o.Opaque.Count > 0 || o.Trusted.Count > 0 || o.Assumed.Count > 0 || o.HiddenAssumes.Count > 0) &&
                (d.Relies.Contains(o.Ref) || d.Boundaries.Contains(o.Ref))))
            {
                changed |= d.OpaqueCalls.Include(dependency.OpaqueCalls);
                foreach (var contract in dependency.Trusted.ToArray())
                    changed |= d.Trusted.Add(contract);
                // A recursive method relies on its own contract as well.
                foreach (var assumption in dependency.Assumed.Concat(dependency.HiddenAssumes).ToArray())
                    changed |= d.Assumed.Add(assumption);
            }
            if (!d.Result.StartsWith("proved")) continue;
            // Proved only for spans up to some length is not proved: a caller
            // may pass a longer one.
            int b = done.FindIndex(o => ProofRules.BlocksCaller(d.Width, o.Width,
                d.DeterminateCalls.Contains(o.Ref) ? o.ReportedResult : o.Result, d.Relies.Contains(o.Ref), d.Boundaries.Contains(o.Ref)));
            if (b < 0)
                continue;
            var broken = done[b];
            string reason = d.DeterminateCalls.Contains(broken.Ref) && broken.DeterminismSkip != null ? "the determinism of " :
                d.Relies.Contains(broken.Ref) ? "the contract of " : "the object checks in ";
            done[i] = d with { Result = $"relies on {reason}{broken.Ref.Key[..broken.Ref.Key.IndexOf('(')]}, which is {(broken.ReportedResult.StartsWith("proved") ? broken.ReportedResult : "not proved")}" };
            changed = true;
        }
    }
}
static bool ExpectedFailure(ProofResult check)
{
    const string skip = "skipped: ";
    bool expectsSkip = check.Reason?.StartsWith(skip, StringComparison.Ordinal) == true;
    string? reason = expectsSkip ? check.Reason![skip.Length..] : check.Reason;
    // Empty alternatives match every string. An explicit reason must supply
    // at least one nonempty match for each reported problem.
    var alternatives = reason?.Split('|', StringSplitOptions.TrimEntries);
    // Match the failure itself, never an incidental substring of a displayed
    // input or location. An explicit witness such as "x' = 5" is also valid.
    bool Matches(string problem, List<string>? inputs = null) => alternatives != null &&
        alternatives.Any(r => OutcomePolicy.ReasonMatches(r.Length, problem.Contains(r, StringComparison.Ordinal) ||
            r.Contains(" = ", StringComparison.Ordinal) && inputs != null &&
            inputs.Any(value => value == r || value.StartsWith(r + " (", StringComparison.Ordinal))));
    if (expectsSkip)
        return check.ReportedResult.StartsWith(skip, StringComparison.Ordinal) && Matches(check.ReportedResult[skip.Length..]);
    bool dependency = check.Result.StartsWith("relies on ", StringComparison.Ordinal);
    bool allMatch = reason != null && (dependency ? Matches(check.Result) :
        check.Found.Count != 0 && check.Found.All(f => f.Failure != null && Matches(f.Failure, f.Inputs)));
    return OutcomePolicy.Expected(check.Refuted, dependency, check.HasUnknown, reason != null, allMatch);
}

static string ShortName(MethodRef method) => method.Key[..method.Key.IndexOf('(')];

(string Message, bool Ok) DescribeCheck(ProofResult d)
{
    // A [ProveFails] spec checks the check: Z3 must find its counterexample
    // (a timeout or a z3 that didn't run doesn't count), or, when its reason
    // says so, it must rely on a contract that isn't proved. With a reason,
    // every problem found must be for that reason (or one of "a|b"): another
    // failure beside it is a failure of its own. No question may go
    // unanswered either: an unknown solver answer beside the expected failure isn't
    // a counterexample.
    // A reason "skipped: ..." says what the prover can't decide: the spec
    // must be skipped for it, never proved.
    string result = d.ReportedResult;
    bool ok = d.MustFail ? ExpectedFailure(d) : result.StartsWith("proved");
    if (d.DeterminismSkip is { } skip && skip != d.Result)
        result += d.Result.StartsWith("proved") ? $" (contract {d.Result})"
            : skip.Contains("[Deterministic]") ? $" ({skip})" : $" ([Deterministic] {skip})";
    if (d.ReachStatus is { } reach)
    {
        ok = d.ReachWitness != null;
        result = ok ? $"{reach} when {d.ReachWitness}" : "unreachable (all finite histories)";
    }
    if (result.StartsWith("proved") && d.Ref.M.HasAttribute(d.Ref.H, "DecisionTableAttribute"))
        result += " (decision table)";
    if (result.StartsWith("proved") && (d.Ref.M.HasAttribute(d.Ref.H, "StateMachineAttribute") || d.Ref.M.HasAttribute(d.Ref.H, "AggregateAttribute")))
    {
        result += " (all finite histories)";
        if (d.InferredBounds != null) result += " (inferred and proved " + d.InferredBounds + ")";
    }
    if (result.StartsWith("proved") && d.Concurrency is { } concurrency)
    {
        var reader = d.Ref.M.R;
        bool inputs = reader.GetMethodDefinition(d.Ref.H).GetParameters().Any(p => reader.GetParameter(p).SequenceNumber > 0);
        string domain = inputs ? "all allowed inputs, " : "";
        result += $" ({domain}all interleavings, {concurrency.Workers} workers, sequential consistency)";
    }
    if (result.StartsWith("proved") && d.Ref.M.Attribute(d.Ref.H, "EquivalentToAttribute", out string? reference))
        result += $" (equivalent to {reference})";
    if (result.StartsWith("proved") && d.Ref.M.HasAttribute(d.Ref.H, "DeterministicAttribute"))
        result += " (deterministic)";
    if (result.StartsWith("proved") && d.CheckedReceivers.Count > 0)
        result += " (receiver implementations checked: " + string.Join(", ", d.CheckedReceivers.Order(StringComparer.Ordinal)) + ")";
    if (result.StartsWith("proved") && d.UncheckedReceivers.Count > 0)
        result += " (receiver implementations not checked: " + string.Join(", ", d.UncheckedReceivers.Order(StringComparer.Ordinal)) + ")";
    if (result.StartsWith("proved") && d.ReleaseOpen)
        result += " (does not check that every pooled array or disposable object is released)";
    // The proof covers the contract's placeholder, never the method it is for.
    if (result.StartsWith("proved") && world.TrustedTarget(d.Ref.M, d.Ref.H) is { } trustedFor)
        result += d.Ref.M.HasAttribute(d.Ref.H, "StatefulModelAttribute")
            ? $" (checked the model from empty state, {trustedFor} is not checked)"
            : $" (the contract is possible, {trustedFor} is not checked)";
    var verified = d.Relies.Except(d.Trusted).ToList();
    if (result.StartsWith("proved") && verified.Count > 0)
        result += " (with the contracts of " + string.Join(", ", verified.Select(r => r.Key[..r.Key.IndexOf('(')]).Order()) + ")";
    if (d.BodyMethods is { } bodies)
    {
        string names = string.Join(", ", bodies.Select(key => key[..key.IndexOf('(')]));
        if (d.Result == "proved") result += $" (checked using the implementation of {names})";
        else result = bodies.Length == 1
            ? $"the contract of {names} is too weak here. Its body proves this"
            : $"the contracts of {names} are too weak together. Their bodies prove this";
    }
    if (d.MustFail)
        result = !ok ? "should fail but " + result
               : result.StartsWith("skipped: ", StringComparison.Ordinal) ? "skipped, as it must: " + result["skipped: ".Length..]
               : "fails, as it must: " + result;
    if (d.Profile is { } profile && (profile.BudgetExpired || d.HasUnknown))
        result += profile.ContractHint();
    foreach (string path in d.Intrinsics) result += " (" + path + ")";
    result += assumptions;
    foreach (var accepted in new[] { false, true })
    {
        string prefix = accepted ? " (accepted by policy: " : " (conditional on ";
        var helpers = d.Opaque.Where(key => accepted == d.OpaqueCalls.Accepted(key)).Order().ToArray();
        if (helpers.Length != 0)
            result += prefix + "pure, total, deterministic " + string.Join(", ", helpers) + ")";
        var contracts = d.Trusted.Where(t => world.AcceptedContract(t) == accepted).ToArray();
        if (contracts.Length != 0)
            result += prefix + "the trusted contract " + string.Join(", ", contracts.Select(t => $"{ShortName(t)} for {world.TrustedTarget(t.M, t.H)}").Order(StringComparer.Ordinal)) + ")";
        var sites = d.Unverified.Where(a => a.Accepted == accepted).ToArray();
        if (sites.Length != 0)
            result += prefix + TrustedAssume.Describe(sites) + ")";
    }
    if (OutcomePolicy.NeedsUnconditional(options.RequireTrusted, ok, shims.Length != 0 || d.NeedsApproval(world), d.MustFail))
    {
        ok = false;
        result = "requires approved assumptions: " + result;
    }
    bool unapproved = shims.Length != 0 || d.Unverified.Count != 0 || d.Opaque.Count != 0
        || d.Trusted.Any(t => !options.AllowedAssumptions.Contains(ShortName(t)));
    if (OutcomePolicy.NeedsUnconditional(options.RequireUnconditional, ok, unapproved, d.MustFail))
    {
        ok = false;
        result = "requires an unconditional proof: " + result;
    }
    return (result, ok);
}

// A parent can ask to ignore SIGTERM. The report has already ended then.
progress?.Locked(() => reporting = !stopped);
if (stopped) return 1;
// A run with nothing else to report still says what it checked.
bool onlyConstructors = done.All(d => Unremarkable(d, DescribeCheck(d).Ok));
for (int di = 0; di < done.Count; di++)
{
    var d = done[di];
    var (result, ok) = DescribeCheck(d);
    if (!ok)
        failures++;
    if (Unremarkable(d, ok) && !onlyConstructors) continue;
    // Already printed, unless its result changed after all.
    if (!onlyConstructors && di < shown.Count && shown[di] == (result, ok)) continue;
    var suggested = d.Conditional ? null : d.Suggested;
    if (suggested != null && d.Relies.Concat(d.Boundaries).Any(r => !done.Any(o => o.Ref == r && OutcomePolicy.VerifiedAt(d.Width, o.Width, o.Result))))
        suggested = null;
    Show(d, result, ok, suggested);
}

void Show(ProofResult d, string result, bool ok, ContractSuggestion? suggested)
{
    bool conditional = shims.Length != 0 || d.Conditional;
    if (options.Coverage && !stopped) editorPoints!.Record(d, ok, conditional, jsonChecks);
    if (options.Json)
    {
        Console.Write((jsonChecks++ == 0 ? "{\"checks\":[" : ",") + JsonSerializer.Serialize(
            JsonReport.Check(d, result, ok, suggested, conditional, world)));
        return;
    }
    Console.WriteLine($"{(ok ? "ok  " : "FAIL")} {d.Name} (nint {d.Width}): {result} [{d.Ms} ms]");
    if (suggested != null)
    {
        Console.WriteLine("       Verified suggestion for " + d.Ref.Key);
        foreach (string line in suggested.Lines)
            Console.WriteLine("         " + line);
    }
    if (editor)
    {
        // Anchor the lens to the checked method. A failure's diagnostic may
        // instead point inside a helper (for example an indirect allocation).
        var start = d.Ref.M == specs ? d.Ref.M.SourceAt(d.Ref.H, 0) : null;
        bool success = d.CoversLines(ok);
        Console.WriteLine("PROVE_EDITOR " + JsonSerializer.Serialize(new {
            assembly = d.Ref.M.Name, method = d.Ref.Key, width = d.Width,
            name = d.Name, file = start?.File, line = start?.Line, ms = d.Ms, result, explanations = d.Explanations,
            reached = success ? d.Reached?.Order() : null,
            undecidedPoints = success ? d.UndecidedPoints?.Except(d.Reached!).Order() : null,
            dataflow = success && d.Analyzed != null ? new {
                analysis = d.AnalysisName,
                points = d.Analyzed.Order()
            } : null,
            uncheckedPoints = !ok && d.Ref.M == specs ? editorPoints?.For(d.Ref)?.Values.Order() : null,
            coverageConditional = OutcomePolicy.ConditionalCoverage(d.ReportedResult, conditional),
            bindings = world.Editor!.Bindings(d.Ref), suggestions = suggested?.Lines, opaqueAssumptions = d.Opaque.Where(key => !d.OpaqueCalls.Accepted(key)).Order(),
            proved = d.ReachStatus == null && OutcomePolicy.EditorProof(shims.Length + (d.NeedsApproval(world) ? 1 : 0), ok, d.MustFail, d.ReportedResult), ok
        }));
    }
    foreach (string replay in d.Replays)
        Console.WriteLine("       " + replay);
    bool reported = false;
    foreach (var issue in d.Diagnostics)
    {
        bool error = issue.IsError;
        // A missed contract also affects how to interpret a counterexample.
        if (error == ok && issue.Code != "PROVE012") continue;
        reported |= error;
        string message = $"{d.Name} (nint {d.Width}): {issue.Message} (IL_{issue.Pc:x4})";
        if (options.Msbuild)
        {
            var method = issue.Site ?? d.Ref;
            var src = method.M.SourceAt(method.H, issue.Pc);
            string place = src is var (file, line, column) ? $"{file}({line},{column})" : d.Ref.M.Name;
            Console.WriteLine($"{place}: {(error ? "error" : "warning")} {issue.Code}: {message}");
        }
        else if (!error)
            Console.WriteLine($"WARN {issue.Code}: {message}");
    }
    if (!ok && options.Msbuild && !reported)
    {
        // As a compiler's errors, at the line each problem is at (or the
        // method's first), for an editor's error list. A spec that should
        // have failed, was skipped or relied on an unproved contract has
        // only its own line.
        // One error per line: an editor reads one line as one error.
        var found = d.MustFail || d.Found.Count == 0
            ? (result.StartsWith("z3 failed", StringComparison.Ordinal) ? [result.Split('\n')[0]] : result.Split('\n'))
                .Select(l => l.Trim()).Where(l => l.Length > 0).Select(l => (l, d.Ref, -1, (ProofCaller?)null, (Requirement?)null, false)).ToList()
            : (editor ? d.Found : Findings.Shorten(d.Found)).Select(f => (f.Text, f.At, f.Pc, f.Caller, f.Requirement, d.IsLineFailure(f))).ToList();
        foreach (var (text, at, atPc, caller, requirement, lineFailure) in found)
        {
            var src = at?.M.SourceAt(at.H, Math.Max(atPc, 0)) ?? d.Ref.M.SourceAt(d.Ref.H, 0);
            string place = src is var (file, line, column) ? $"{file}({line},{column})" : d.Ref.M.Name;
            // Preserve the skip status when an arena finding supplies its own source location.
            var diagnostic = editor && result == "skipped: " + text ? result : text;
            Console.WriteLine($"{place}: error PROVE001: {d.Name} (nint {d.Width}): {diagnostic}");
            if (editor && editorPoints != null && lineFailure && at != null && (at.M != specs || editorPoints.For(at) != null)) Console.WriteLine("PROVE_FAILURE");
            if (editor && requirement != null && at?.M == specs)
                Console.WriteLine("PROVE_REQUIRE " + JsonSerializer.Serialize(new {
                    caller = MetadataTokens.GetRowNumber(at.H), pc = atPc, clause = requirement.Pc,
                    method = requirement.Callee.Key, assembly = requirement.Callee.M.Name
                }));
            if (editor && caller != null && at != null)
                Console.WriteLine("PROVE_TRACE " + JsonSerializer.Serialize(new ProofCaller(at, atPc, caller).Locations()));
        }
    }
}
foreach (var unused in options.AllowedAssumptions.Except(done.SelectMany(d => d.Trusted).Select(ShortName)))
    Console.Error.WriteLine($"prove: warning: no check used --allow-assumption {unused}");
// A misspelled or renamed spec must not pass by checking nothing, nor a
// build whose contracts compiled away (no CONTRACTS_FULL).
bool matched = !OutcomePolicy.Missing(ran, options.Suggest, examined, only != null);
if (options.Coverage)
{
    if (options.WithMutations)
    {
        // The selected proof may exercise many different implementation methods.
        // Use the same complete mutation analysis as --mutate on that assembly.
        try { failures += probe.AnalyzeMutations(options with { Mutate = true, Only = null }, deadline.Token, editorPoints); }
        catch (System.ComponentModel.Win32Exception e) { return SolverFailed(e); }
    }
    coverageSummary = editorPoints!.Summary(options);
    var current = CoverageBaseline.Create(editorPoints.Target.Name, options, coverageSummary);
    if (baseline != null)
    {
        coverageSummary.regressions = current.Compare(baseline);
        if (options.FailOnRegression) coverageSummary.violations.AddRange(coverageSummary.regressions);
    }
    if (options.SaveBaseline != null && matched && failures == 0 && coverageSummary.violations.Count == 0)
    {
        try { current.Save(options.SaveBaseline); }
        catch (Exception e) when (e is IOException or ArgumentException or UnauthorizedAccessException)
        {
            Cli.Error("Cannot save baseline: " + e.Message);
            if (options.Json) EndJson(new { expectationsMet = false, error = e.Message });
            return 2;
        }
    }
    if (!options.Json) coverageSummary.Print(editorPoints.Target.Name, options.Msbuild, options.WithMutations);
    failures += coverageSummary.violations.Count;
}
bool expectationsMet = OutcomePolicy.Success(matched, failures);
string? selectionError = matched ? null
    : only == null ? "No checks found (is CONTRACTS_FULL defined?)"
    : !options.Suggest ? "No spec named " + only
    : foundName ? $"No eligible method named {only} for discovery or proof"
    : "No method named " + only;
if (options.Json)
    EndJson(shims.Length == 0 ? new { expectationsMet, error = selectionError, discovery } : new { expectationsMet, error = selectionError, shims });
else if (!matched && options.Msbuild && only == null)
{
    Console.WriteLine("prove: error PROVE003: no [Prove] spec, [DecisionTable], [StateMachine], [Aggregate], [ConcurrentProve], [Pure], [NoEscape], [NoAlloc], [NoOverflow], [NoThrow], [MustThrow], [Throws], [EquivalentTo] or [Deterministic] method or contract to prove (is CONTRACTS_FULL defined?)");
}
else if (!matched && options.Msbuild)
    Console.WriteLine($"prove: error PROVE003: {selectionError}");
else if (!matched)
    Console.WriteLine(options.Suggest ? $"FAIL {selectionError}" : $"FAIL no spec{(only != null ? " named " + only : "")}");
return expectationsMet ? 0 : 1;

sealed record Finding(string Text, MethodRef At, int Pc, ProofCaller? Caller, Requirement? Requirement,
    string? Answer = null, List<string>? Inputs = null, bool UnderInvariant = false, ConcurrentSchedule? Schedule = null,
    string? Failure = null, bool MutationDifference = false);

sealed partial record ProofResult(string Name, int Width, MethodRef Ref, bool MustFail, string? Reason, bool Refuted,
    string Result, HashSet<MethodRef> Relies, HashSet<MethodRef> Boundaries, long Ms, List<string> Replays,
    List<Explanation>? Explanations, List<ProofDiagnostic> Diagnostics, ContractSuggestion? Suggested, List<Finding> Found, ConcurrentSetup? Concurrency, HashSet<string>? Thrown = null)
{
    public HashSet<int>? Reached { get; init; }
    public HashSet<int>? UndecidedPoints { get; init; }
    public HashSet<int>? Analyzed { get; init; }
    public bool ScopeFailure { get; init; }
    public string[]? BodyMethods { get; init; }
    public CheckProfile? Profile { get; init; }
    // A caller using equal results needs the comparison to pass too.
    // Other callers can still rely on a separately established contract.
    public HashSet<MethodRef> DeterminateCalls { get; init; } = [];
    public string? DeterminismSkip { get; init; }
    public string ReportedResult => DeterminismSkip != null && Result.StartsWith("proved") ? DeterminismSkip : Result;
    public string? ReachWitness { get; init; }
    public string? ReachStatus => Result == "proved" && Ref.M.HasAttribute(Ref.H, "ReachableAttribute")
        ? ReachWitness == null ? "unreachable" : "reachable" : null;
    public OpaqueUses OpaqueCalls { get; init; } = new();
    public IReadOnlyCollection<string> Opaque => OpaqueCalls.Names;
    public bool NeedsApproval(World world) => OpaqueCalls.NeedsApproval ||
        Trusted.Any(t => !world.AcceptedContract(t)) || Unverified.Any(a => !a.Accepted);
    // Contracts from [AssumeContract] behind this result, a counterexample included.
    public HashSet<MethodRef> Trusted { get; init; } = [];
    public HashSet<TrustedAssume> Assumed { get; init; } = [];
    public HashSet<TrustedAssume> HiddenAssumes { get; init; } = [];
    // Ordinary assumptions exclude executions. Runtime contracts also
    // determine the behavior of the execution witnessing a counterexample.
    public IReadOnlyCollection<TrustedAssume> Unverified => Result.StartsWith("proved", StringComparison.Ordinal)
        ? Assumed : Refuted ? Assumed.Where(a => a.RuntimeKind != null).ToArray() : [];
    public bool Conditional => Opaque.Count != 0 || Trusted.Count != 0 || Unverified.Count != 0;
    public bool SolverUnknown { get; init; }
    public bool HasUnknown => SolverUnknown || Found.Any(f => f.Answer == "unknown");
    public string? InferredBounds { get; init; }
    public SortedSet<string> Intrinsics { get; init; } = [];
    public bool ReleaseOpen { get; init; }
    public HashSet<string> CheckedReceivers { get; init; } = [];
    public HashSet<string> UncheckedReceivers { get; init; } = [];
}

sealed class Unsupported(string message) : Exception(message);

// ---------------------------------------------------------------- metadata

sealed partial class Module
{
    public readonly MetadataReader R;
    public readonly PEReader Pe;
    public readonly string Name;

    public Module(string path)
    {
        Pe = new PEReader(File.OpenRead(path));
        R = Pe.GetMetadataReader();
        Name = Path.GetFileNameWithoutExtension(path);
        _path = path;
    }

    readonly string _path;
    public string Folder => Path.GetDirectoryName(Path.GetFullPath(_path))!;
    MetadataReader? _pdb;
    bool _pdbRead;
    readonly Lock _metadataLock = new();

    // Where in the source an IL offset of a method is: the sequence point
    // at or before it (the first, for an offset before them all), from the
    // portable PDB beside the assembly or embedded in it. Null without one.
    // (From zero-csharp's sdk-prove work.)
    public (string File, int Line, int Column)? SourceAt(MethodDefinitionHandle h, int offset)
        => SpanAt(h, offset) is { } span ? (span.file, span.line, span.column) : null;

    MetadataReader? PortablePdb()
    {
        lock (_metadataLock)
        {
            if (!_pdbRead)
            {
                _pdbRead = true;
                // Embedded, or the one beside it whose id matches this build's
                // (a stale PDB would give other lines, or none).
                try
                {
                    if (Pe.TryOpenAssociatedPortablePdb(_path, f => File.Exists(f) ? File.OpenRead(f) : null, out var provider, out _) && provider is not null)
                        _pdb = provider.GetMetadataReader();
                }
                catch (BadImageFormatException) { }  // a Windows PDB: no lines
                // Unreadable (permissions, locked): no lines, not a crash after
                // every proof has run.
                catch (Exception e) when (e is IOException or UnauthorizedAccessException or InvalidOperationException) { }
            }
        }
        return _pdb;
    }

    public SourceSpan? SpanAt(MethodDefinitionHandle h, int offset)
    {
        if (PortablePdb() is not { } pdb) return null;
        SequencePoint? best = null;
        try
        {
            var info = pdb.GetMethodDebugInformation(h.ToDebugInformationHandle());
            foreach (var sp in info.GetSequencePoints())
            {
                if (sp.IsHidden)
                    continue;
                if (best is null || sp.Offset <= offset && (best.Value.Offset > offset || sp.Offset >= best.Value.Offset))
                    best = sp;
            }
        }
        catch (BadImageFormatException) { return null; }
        if (best is not { } b)
            return null;
        return new(SourcePath(pdb, b.Document), b.StartLine, b.StartColumn, b.EndLine, b.EndColumn);
    }

    public string TypeName(EntityHandle h) => h.Kind switch
    {
        HandleKind.TypeDefinition => DefName((TypeDefinitionHandle)h),
        HandleKind.TypeReference => RefName((TypeReferenceHandle)h),
        HandleKind.TypeSpecification => R.GetTypeSpecification((TypeSpecificationHandle)h).DecodeSignature(new TypeText(this), null),
        _ => "?",
    };

    string DefName(TypeDefinitionHandle h)
    {
        var t = R.GetTypeDefinition(h);
        string n = R.GetString(t.Name);
        if (t.GetDeclaringType() is { IsNil: false } d)
            return DefName(d) + "/" + n;
        string ns = R.GetString(t.Namespace);
        return ns.Length == 0 ? n : ns + "." + n;
    }

    string RefName(TypeReferenceHandle h)
    {
        var t = R.GetTypeReference(h);
        string n = R.GetString(t.Name);
        if (t.ResolutionScope.Kind == HandleKind.TypeReference)
            return RefName((TypeReferenceHandle)t.ResolutionScope) + "/" + n;
        string ns = R.GetString(t.Namespace);
        return ns.Length == 0 ? n : ns + "." + n;
    }

    // F# writes the constructors of records and unions. Only metadata uses an
    // attribute's, such as those in the bundled Prove.fs. A constructor with
    // an annotation of its own was meant to be checked.
    public bool GeneratedConstructor(MethodDefinitionHandle h)
    {
        var md = R.GetMethodDefinition(h);
        foreach (var ca in md.GetCustomAttributes())
        {
            var ctor = R.GetCustomAttribute(ca).Constructor;
            string name = TypeName(ctor.Kind == HandleKind.MemberReference
                ? R.GetMemberReference((MemberReferenceHandle)ctor).Parent
                : R.GetMethodDefinition((MethodDefinitionHandle)ctor).GetDeclaringType());
            if (!name.StartsWith("System.Runtime.CompilerServices.", StringComparison.Ordinal)
                && !name.StartsWith("System.Diagnostics.", StringComparison.Ordinal)) return false;
        }
        var type = R.GetTypeDefinition(md.GetDeclaringType());
        return !type.BaseType.IsNil && TypeName(type.BaseType) == "System.Attribute" || FSharpData(type);
    }

    // A record, a union, or the nested type of one union case.
    bool FSharpData(TypeDefinition type)
        => HasFSharpKind(type, FSharpKind.RecordType) || HasFSharpKind(type, FSharpKind.SumType)
            || !type.GetDeclaringType().IsNil && type.BaseType == (EntityHandle)type.GetDeclaringType()
                && FSharpData(R.GetTypeDefinition(type.GetDeclaringType()));

    public bool HasAttribute(MethodDefinitionHandle h, string attributeName)
        => Attribute(h, attributeName, out _);

    // [CompilerFeatureRequired(feature)] among the attributes.
    public bool RequiresFeature(CustomAttributeHandleCollection attributes, string feature)
    {
        foreach (var ca in attributes)
        {
            var a = R.GetCustomAttribute(ca);
            EntityHandle type = a.Constructor.Kind == HandleKind.MemberReference
                ? R.GetMemberReference((MemberReferenceHandle)a.Constructor).Parent
                : R.GetMethodDefinition((MethodDefinitionHandle)a.Constructor).GetDeclaringType();
            if (TypeName(type) != "System.Runtime.CompilerServices.CompilerFeatureRequiredAttribute")
                continue;
            var blob = R.GetBlobReader(a.Value);
            if (blob.Length < 3 || blob.ReadUInt16() != 1 || blob.ReadSerializedString() != feature)
                continue;
            // IsOptional = true: a compiler that doesn't know it may go on.
            bool optional = false;
            if (blob.RemainingBytes >= 2)
                for (int n = blob.ReadUInt16(); n > 0 && blob.RemainingBytes > 0; n--)
                {
                    blob.ReadByte();                              // field or property
                    byte kind = blob.ReadByte();                  // its type
                    string? name = blob.ReadSerializedString();
                    if (kind != 0x02)                             // only bools are expected
                        break;
                    bool value = blob.ReadBoolean();
                    optional |= name == "IsOptional" && value;
                }
            if (!optional)
                return true;
        }
        return false;
    }

    // Whether any of these attributes is of the named type (by simple name).
    public bool Has(CustomAttributeHandleCollection attributes, string attributeName, bool exact = false)
    {
        foreach (var ca in attributes)
        {
            var a = R.GetCustomAttribute(ca);
            EntityHandle type = a.Constructor.Kind == HandleKind.MemberReference
                ? R.GetMemberReference((MemberReferenceHandle)a.Constructor).Parent
                : R.GetMethodDefinition((MethodDefinitionHandle)a.Constructor).GetDeclaringType();
            string n = TypeName(type);
            if (n == attributeName || !exact && n.EndsWith("." + attributeName, StringComparison.Ordinal))
                return true;
        }
        return false;
    }

    // A scalar NullableAttribute applies throughout the type. A vector
    // describes it in preorder: the array first, then its element.
    byte? AttributeByte(CustomAttributeHandleCollection attributes, string attributeName, int index = 0)
    {
        foreach (var ca in attributes)
        {
            var a = R.GetCustomAttribute(ca);
            EntityHandle type = a.Constructor.Kind == HandleKind.MemberReference
                ? R.GetMemberReference((MemberReferenceHandle)a.Constructor).Parent
                : R.GetMethodDefinition((MethodDefinitionHandle)a.Constructor).GetDeclaringType();
            string n = TypeName(type);
            if (n != attributeName && !n.EndsWith("." + attributeName, StringComparison.Ordinal))
                continue;
            var blob = R.GetBlobReader(a.Value);
            if (blob.Length < 5 || blob.ReadUInt16() != 1)
                return null;
            // byte: prolog, the byte, no named arguments (5 bytes in all);
            // byte[]: prolog, a count, the bytes.
            if (blob.Length == 5)
                return blob.ReadByte();
            if (blob.RemainingBytes < 4) return 0;
            uint count = blob.ReadUInt32();
            if (count <= index || count > blob.RemainingBytes - 2) return 0;
            blob.Offset += index;
            return blob.ReadByte();
        }
        return null;
    }

    // C#'s (and F# 9's) nullable annotation of a method's return (seq 0) or
    // parameter (seq 1..), or nested type (index in the nullable attribute,
    // e.g. 1 for an array element): 1 not null, 2 maybe null, 0 or
    // null when it says nothing (nullable-oblivious code). Read from the
    // parameter's NullableAttribute, else the NullableContextAttribute of
    // the method, its type or the types around that.
    // [AllowNull], [MaybeNull], [MaybeNullWhen] and [NotNullIfNotNull]
    // make it maybe null. In an assembly built with nullablePublicOnly, a
    // member not visible outside it has no annotations of its own, so it says
    // nothing (the type's context would be wrong for it).
    public byte Nullness(MethodDefinitionHandle h, int seq, int argument = 0)
    {
        var md = R.GetMethodDefinition(h);
        if (!Annotated((int)(md.Attributes & MethodAttributes.MemberAccessMask), md.GetDeclaringType()))
            return 0;
        // C# keeps [AllowNull] / [MaybeNull] written on a property on the
        // property's row: the setter's value, the getter's result.
        if (argument == 0 && (md.Attributes & MethodAttributes.SpecialName) != 0 && PropertyOf(h) is { } prop)
        {
            var pa = prop.GetCustomAttributes();
            bool setter = prop.GetAccessors().Setter == h;  // also IFoo.set_X
            int last = md.DecodeSignature(new TypeText(this), null).ParameterTypes.Length;
            if (setter && seq > 0 && seq == last && Has(pa, "AllowNullAttribute")
                || !setter && seq == 0 && Has(pa, "MaybeNullAttribute"))
                return 2;
        }
        foreach (var ph in md.GetParameters())
        {
            var p = R.GetParameter(ph);
            if (p.SequenceNumber != seq)
                continue;
            var attrs = p.GetCustomAttributes();
            if (argument == 0 && (Has(attrs, "AllowNullAttribute") || Has(attrs, "MaybeNullAttribute")
                || Has(attrs, "MaybeNullWhenAttribute") || Has(attrs, "NotNullIfNotNullAttribute")))
                return 2;
            if (AttributeByte(attrs, "NullableAttribute", argument) is byte b)
                return b;
        }
        return NullableContext(md);
    }

    // A T[] signature can still be instantiated with nullable elements
    // when T itself is unconstrained or constrained to class?.
    public bool NonNullTypeParameter(MethodDefinitionHandle h, int index)
    {
        var md = R.GetMethodDefinition(h);
        foreach (var handle in md.GetGenericParameters())
        {
            var parameter = R.GetGenericParameter(handle);
            if (parameter.Index == index)
                return (AttributeByte(parameter.GetCustomAttributes(), "NullableAttribute") ?? NullableContext(md)) == 1;
        }
        return false;
    }

    byte NullableContext(MethodDefinition md)
    {
        if (AttributeByte(md.GetCustomAttributes(), "NullableContextAttribute") is byte m)
            return m;
        for (var th = md.GetDeclaringType(); !th.IsNil; th = R.GetTypeDefinition(th).GetDeclaringType())
            if (AttributeByte(R.GetTypeDefinition(th).GetCustomAttributes(), "NullableContextAttribute") is byte t)
                return t;
        return 0;
    }

    // The property an accessor belongs to.
    Dictionary<MethodDefinitionHandle, PropertyDefinitionHandle>? _propertyOf;
    PropertyDefinition? PropertyOf(MethodDefinitionHandle accessor)
    {
        var map = LazyInitializer.EnsureInitialized(ref _propertyOf, ReadAccessors);
        return map.TryGetValue(accessor, out var found) ? R.GetPropertyDefinition(found) : null;
    }

    Dictionary<MethodDefinitionHandle, PropertyDefinitionHandle> ReadAccessors()
    {
        var map = new Dictionary<MethodDefinitionHandle, PropertyDefinitionHandle>();
        foreach (var ph in R.PropertyDefinitions)
        {
            var acc = R.GetPropertyDefinition(ph).GetAccessors();
            if (!acc.Getter.IsNil) map[acc.Getter] = ph;
            if (!acc.Setter.IsNil) map[acc.Setter] = ph;
        }
        return map;
    }

    // A field's declared nullness, as Nullness reads a parameter's: 1 never
    // null, 2 may be null, 0 not said.
    public byte FieldNullness(FieldDefinitionHandle h, int argument = 0)
    {
        var fd = R.GetFieldDefinition(h);
        if (!Annotated((int)(fd.Attributes & FieldAttributes.FieldAccessMask), fd.GetDeclaringType()))
            return 0;
        var attrs = fd.GetCustomAttributes();
        if (argument == 0 && (Has(attrs, "AllowNullAttribute") || Has(attrs, "MaybeNullAttribute")))
            return 2;
        if (AttributeByte(attrs, "NullableAttribute", argument) is byte b)
            return b;
        for (var th = fd.GetDeclaringType(); !th.IsNil; th = R.GetTypeDefinition(th).GetDeclaringType())
            if (AttributeByte(R.GetTypeDefinition(th).GetCustomAttributes(), "NullableContextAttribute") is byte t)
                return t;
        return 0;
    }

    // Whether a member (its access, as the MemberAccessMask bits methods and
    // fields share) carries nullable annotations: always, but in a build
    // with nullablePublicOnly, which keeps them only on what other
    // assemblies see: public and protected members of such types, and with
    // NullablePublicOnly(true) (InternalsVisibleTo) internal ones too.
    bool Annotated(int access, TypeDefinitionHandle declaring)
    {
        if (AttributeByte(R.GetModuleDefinition().GetCustomAttributes(), "NullablePublicOnlyAttribute") is not byte internals)
            return true;
        // 6 public, 4 family, 5 family-or-assembly; 3 assembly (internal).
        if (access is not (6 or 4 or 5) && !(internals == 1 && access == 3))
            return false;
        for (var th = declaring; !th.IsNil; th = R.GetTypeDefinition(th).GetDeclaringType())
            switch (R.GetTypeDefinition(th).Attributes & TypeAttributes.VisibilityMask)
            {
                case TypeAttributes.Public or TypeAttributes.NestedPublic or TypeAttributes.NestedFamily or TypeAttributes.NestedFamORAssem:
                    break;
                case TypeAttributes.NotPublic or TypeAttributes.NestedAssembly when internals == 1:
                    break;
                default:
                    return false;
            }
        return true;
    }

    public enum FSharpKind { SumType = 1, RecordType = 2, UnionCase = 8 }

    public bool HasFSharpKind(TypeDefinition td, FSharpKind kind)
        => FSharpMapping(td.GetCustomAttributes(), kind, out _);

    public bool FSharpMapping(CustomAttributeHandleCollection attributes, FSharpKind kind, out int? sequence)
    {
        sequence = null;
        foreach (var ca in attributes)
        {
            var a = R.GetCustomAttribute(ca);
            // The attribute constructor may be local when reading FSharp.Core itself.
            EntityHandle parent;
            MethodSignature<string> sig;
            if (a.Constructor.Kind == HandleKind.MemberReference)
            {
                var mr = R.GetMemberReference((MemberReferenceHandle)a.Constructor);
                (parent, sig) = (mr.Parent, mr.DecodeMethodSignature(new TypeText(this), null));
            }
            else
            {
                var cd = R.GetMethodDefinition((MethodDefinitionHandle)a.Constructor);
                (parent, sig) = (cd.GetDeclaringType(), cd.DecodeSignature(new TypeText(this), null));
            }
            if (TypeName(parent) != "Microsoft.FSharp.Core.CompilationMappingAttribute")
                continue;
            // Only the constructors that start with SourceConstructFlags (one
            // takes a resource name first).
            if (sig is not { ParameterTypes: [var first, ..] }
                || first != "Microsoft.FSharp.Core.SourceConstructFlags")
                continue;
            var blob = R.GetBlobReader(a.Value);
            blob.ReadUInt16();  // prolog
            // SourceConstructFlags stores the kind in the low five bits.
            if (blob.RemainingBytes >= 4 && (blob.ReadInt32() & 31) == (int)kind)
            {
                if (sig.ParameterTypes is [_, "Int32"] && blob.RemainingBytes >= 6)
                    sequence = blob.ReadInt32();
                return true;
            }
        }
        return false;
    }

    // An F# assembly: its own code can't make an array or an F# type null
    // (but with Unchecked.defaultof).
    public bool IsFSharp => Has(R.GetAssemblyDefinition().GetCustomAttributes(), "FSharpInterfaceDataVersionAttribute");

    public ImmutableArray<string> AttributeParameters(CustomAttribute attr) =>
        attr.Constructor.Kind == HandleKind.MemberReference
            ? R.GetMemberReference((MemberReferenceHandle)attr.Constructor).DecodeMethodSignature(new TypeText(this), null).ParameterTypes
            : R.GetMethodDefinition((MethodDefinitionHandle)attr.Constructor).DecodeSignature(new TypeText(this), null).ParameterTypes;

    // Whether the method has the attribute, and its first argument if that
    // is a string ([ProveFails("calls FailFast")]).
    public bool Attribute(MethodDefinitionHandle h, string attributeName, out string? text)
    {
        text = null;
        if (FindAttribute(h, attributeName) is not { } a) return false;
        // A parameterless constructor leaves the named-argument count right
        // after the prolog. Its low byte is not a serialized string length.
        if (AttributeParameters(a) is not ["String", ..]) return true;
        // Blob: prolog 0x0001, then a SerString (0xFF for null).
        var blob = R.GetBlobReader(a.Value);
        if (blob.Length > 2 && blob.ReadUInt16() == 1 && blob.RemainingBytes > 0)
            text = blob.ReadSerializedString();
        return true;
    }

    public bool MatchesAttribute(CustomAttribute a, string attributeName)
    {
        EntityHandle type = a.Constructor.Kind == HandleKind.MemberReference
            ? R.GetMemberReference((MemberReferenceHandle)a.Constructor).Parent
            : R.GetMethodDefinition((MethodDefinitionHandle)a.Constructor).GetDeclaringType();
        string n = TypeName(type);
        return n == attributeName || n.EndsWith("." + attributeName, StringComparison.Ordinal)
            || n.EndsWith("/" + attributeName, StringComparison.Ordinal);
    }

    public CustomAttribute? FindAttribute(MethodDefinitionHandle h, string attributeName)
    {
        foreach (var ca in R.GetMethodDefinition(h).GetCustomAttributes())
        {
            var a = R.GetCustomAttribute(ca);
            if (MatchesAttribute(a, attributeName)) return a;
        }
        return null;
    }
}

// Types as text, the same for a definition and a reference to it.
sealed class TypeText(Module m, HashSet<string>? pointerTargets = null, HashSet<string>? structs = null,
    HashSet<AssemblyReferenceHandle>? ownershipAssemblies = null) : ISignatureTypeProvider<string, object?>
{
    public string GetPrimitiveType(PrimitiveTypeCode c) => c.ToString();
    public string GetTypeFromDefinition(MetadataReader r, TypeDefinitionHandle h, byte k) => Named(m.TypeName(h), k);
    public string GetTypeFromReference(MetadataReader r, TypeReferenceHandle h, byte k)
    {
        string name = m.TypeName(h);
        // Keep the built-in models for generic collections and spans. The
        // decoder visits their type arguments separately.
        if (ownershipAssemblies != null && !name.Contains('`') &&
            r.GetTypeReference(h).ResolutionScope is { Kind: HandleKind.AssemblyReference } scope)
            ownershipAssemblies.Add((AssemblyReferenceHandle)scope);
        return Named(name, k);
    }
    // A signature marks its structs, also those of an assembly not read.
    string Named(string name, byte kind)
    {
        if (kind == (byte)SignatureTypeKind.ValueType) structs?.Add(name);
        return name;
    }
    public string GetTypeFromSpecification(MetadataReader r, object? c, TypeSpecificationHandle h, byte k)
        => r.GetTypeSpecification(h).DecodeSignature(this, c);
    public string GetSZArrayType(string e) => e + "[]";
    public string GetArrayType(string e, ArrayShape s) => e + "[" + new string(',', s.Rank - 1) + "]";
    public string GetPointerType(string e)
    {
        pointerTargets?.Add(e);
        return e + "*";
    }
    public string GetByReferenceType(string e) => e + "&";
    public string GetPinnedType(string e)
    {
        // Release builds can lower fixed (U* p = &u) to just a pinned U&.
        if (e.EndsWith('&')) pointerTargets?.Add(e[..^1]);
        // A fixed array pins the array itself, exposing its elements.
        else if (e.EndsWith(']') && e.LastIndexOf('[') is >= 0 and int bracket)
            pointerTargets?.Add(e[..bracket]);
        return e;
    }
    public string GetGenericInstantiation(string g, ImmutableArray<string> a) => g + "<" + string.Join(",", a) + ">";
    public string GetGenericTypeParameter(object? c, int i)
        => c is string[] args && (uint)i < (uint)args.Length ? args[i] : "!" + i;
    public string GetGenericMethodParameter(object? c, int i) => "!!" + i;
    public string GetModifiedType(string mod, string t, bool req) => t;
    public string GetFunctionPointerType(MethodSignature<string> s) => "fnptr";
}

sealed record MethodRef(Module M, MethodDefinitionHandle H, string Key);

sealed partial class World
{
    public SolverCache? Cache { get; init; }
    public required int ObjectLimit { get; init; }
    public IReadOnlyList<string> Opaque { get; init; } = [];
    public EditorContracts? Editor;
    public string? ZeroDotnetDirectory;
    public bool ZeroPromotionOom;
    public string? ZeroTargets;
    readonly Dictionary<string, MethodRef> _byKey = new();
    // Keys more than one assembly defines: a reference to one can't be told
    // apart by name, so it isn't followed.
    readonly Dictionary<string, HashSet<string>> _ambiguous = new();
    readonly Dictionary<(Module, string), MethodRef?> _scopedDefinitions = new();
    public readonly List<Module> Modules;
    // Cli appends the specs after all references. The --raw form also
    // takes the specs last, even when the specs are CoreLib itself.
    public Module Specs => Modules[^1];

    // Static fields some method may write, by name ("Type::field"): a store
    // from another assembly names the field through a MemberReference.
    public readonly HashSet<string> StoredStatics = new();
    // Multiple writes disqualify a delegate cache unless every site
    // constructs the same static method group.
    public readonly Dictionary<string, List<(Module M, int Body, int Load, int Store)>> MethodGroupSites = new();
    // A file initializer can store an F# union's progress flag many times.
    public readonly Dictionary<string, (Module, MethodDefinitionHandle)> SoleStaticWriter = new();
    // Multiple stores count even when SoleStaticWriter names one method.
    public readonly HashSet<string> ReassignedStatics = new();

    // The methods of each module that some module read makes into
    // functions (Proof.FunctionTargets): a friend assembly's ldftn of an
    // internal method counts.
    Dictionary<Module, HashSet<MethodDefinitionHandle>>? _functionTargets;
    public HashSet<MethodDefinitionHandle> FunctionTargetsOf(Module m)
    {
        if (_functionTargets is null)
        {
            _functionTargets = new();
            foreach (var reader in Modules)
                foreach (var (tm, th) in Proof.FunctionTargets(this, reader))
                    (_functionTargets.TryGetValue(tm, out var set) ? set : _functionTargets[tm] = new()).Add(th);
        }
        return _functionTargets.TryGetValue(m, out var known) ? known : [];
    }

    // Classes some method other than a static constructor makes with new.
    // One made only by static constructors (F#'s union case without fields)
    // has just the objects they keep.
    public readonly HashSet<string> MadeOutsideCctors = new();

    // Instance fields some method other than their class's constructors
    // stores to ("Type::field"): a C# init accessor sets a readonly one.
    public readonly HashSet<string> StoredOutsideCtors = new();
    // Fields some store gives anything but an object made just before it.
    public readonly HashSet<string> StoredExisting = new();
    // Sole non-constructor write is the compiler's auto-init accessor.
    public readonly HashSet<string> AutoInitFields = new();
    // Types exposed through raw pointers, Unsafe or MemoryMarshal:
    // their bytes may be written as another type's.
    public readonly Dictionary<string, string?> Reinterpreted = new();
    public string? UnmanagedPointerSite;

    // Enum types by name, with their underlying type ("Int32"), and the
    // names of their values (for counterexamples).
    public readonly Dictionary<string, string> Enums = new();
    public readonly Dictionary<string, Dictionary<ulong, string>> EnumNames = new();
    // Keep one display name per value, but allow policies to use any declared name.
    public readonly Dictionary<(string Type, string Canonical), List<string>> EnumAliases = new();

    // A type reference may name a user type in the global namespace
    // even when its defining assembly wasn't supplied.
    public readonly HashSet<string> GlobalReferences = new();
    public readonly HashSet<string> AmbiguousStorage = new();

    // Every type the assemblies define, by name; null for a name two define.
    public readonly Dictionary<string, (Module M, TypeDefinitionHandle H)?> Types = new();
    // ConcreteTypes' answers: they depend only on the assemblies read.
    public readonly Dictionary<string, List<string>?> ConcreteTypes = new();

    // A dependency may have been built against an earlier version of the
    // same assembly. Use the same binding rule for discovery and type layout.
    internal static bool SatisfiesReference(AssemblyName reference, AssemblyName loaded) =>
        loaded.Name == reference.Name && loaded.CultureName == reference.CultureName &&
        loaded.Version >= reference.Version &&
        loaded.GetPublicKeyToken().AsSpan().SequenceEqual(reference.GetPublicKeyToken());

    // Custom runtimes can also ship System.Private.CoreLib.dll with
    // an arbitrary version. Only the framework's version selects .NET rules.
    public readonly Version? FrameworkCoreVersion;

    public World(List<Module> modules)
    {
        Modules = modules;
        foreach (Module m in modules)
            foreach (var h in m.R.TypeReferences)
            {
                var tr = m.R.GetTypeReference(h);
                if (tr.Namespace.IsNil && tr.ResolutionScope.Kind != HandleKind.TypeReference)
                    GlobalReferences.Add(m.R.GetString(tr.Name));
            }
        foreach (Module m in modules)
            foreach (var th in m.R.TypeDefinitions)
            {
                string name = m.TypeName(th);
                if (!Types.TryAdd(name, (m, th)))
                {
                    Types[name] = null;
                    AmbiguousStorage.Add(name);
                }
                var td = m.R.GetTypeDefinition(th);
                if (td.BaseType.IsNil || m.TypeName(td.BaseType) != "System.Enum")
                    continue;
                var names = new Dictionary<ulong, string>();
                foreach (var fh in td.GetFields())
                {
                    var fd = m.R.GetFieldDefinition(fh);
                    if (m.R.GetString(fd.Name) == "value__")
                        Enums.TryAdd(name, fd.DecodeSignature(new TypeText(m), null));
                    else if (!fd.GetDefaultValue().IsNil)
                    {
                        var c = m.R.GetConstant(fd.GetDefaultValue());
                        var blob = m.R.GetBlobReader(c.Value);
                        ulong v = c.TypeCode switch
                        {
                            ConstantTypeCode.SByte => (ulong)blob.ReadSByte(), ConstantTypeCode.Byte => blob.ReadByte(),
                            ConstantTypeCode.Int16 => (ulong)blob.ReadInt16(), ConstantTypeCode.UInt16 => blob.ReadUInt16(),
                            ConstantTypeCode.Int32 => (ulong)blob.ReadInt32(), ConstantTypeCode.UInt32 => blob.ReadUInt32(),
                            ConstantTypeCode.Int64 => (ulong)blob.ReadInt64(), _ => blob.ReadUInt64(),
                        };
                        string label = m.R.GetString(fd.Name);
                        if (!names.TryAdd(v, label))
                        {
                            var key = (name, names[v]);
                            if (!EnumAliases.TryGetValue(key, out var aliases)) EnumAliases[key] = aliases = [];
                            aliases.Add(label);
                        }
                    }
                }
                EnumNames.TryAdd(name, names);
            }
        var identities = modules.Where(m => m.R.IsAssembly)
            .ToDictionary(m => m, m => m.R.GetAssemblyDefinition().GetAssemblyName());

        // A missing dependency can have a namesake in the specs. Never
        // borrow that type's storage width for a reference to the dependency.
        foreach (Module m in modules)
            foreach (var h in m.R.TypeReferences)
            {
                string name = m.TypeName(h);
                var definition = Types.GetValueOrDefault(name);
                if (definition is null && !name.StartsWith("System.", StringComparison.Ordinal)) continue;
                var scope = m.R.GetTypeReference(h).ResolutionScope;
                while (scope.Kind == HandleKind.TypeReference)
                    scope = m.R.GetTypeReference((TypeReferenceHandle)scope).ResolutionScope;
                if (scope.Kind != HandleKind.AssemblyReference)
                {
                    if (m != definition?.M) AmbiguousStorage.Add(name);
                    continue;
                }
                var reference = m.R.GetAssemblyReference((AssemblyReferenceHandle)scope);
                string source = m.R.GetString(reference.Name);
                var requested = reference.GetAssemblyName();
                string token = Convert.ToHexString(requested.GetPublicKeyToken() ?? []);
                bool framework = reference.Culture.IsNil && FrameworkReference(source, token);
                // In --raw mode even CoreLib can be absent. An external
                // System.Int64 could then be a byte-backed enum. Only
                // framework references can stand in for primitive tokens.
                if (definition is not { } def)
                {
                    if (!framework)
                        AmbiguousStorage.Add(name);
                    continue;
                }
                // Only the explicit model for this exact assembly reference
                // can stand in for its definition during storage checks.
                if (def.M.ShimTarget is { } shim && requested.FullName == shim.FullName)
                    continue;
                if (identities.TryGetValue(def.M, out var loaded))
                {
                    if (SatisfiesReference(requested, loaded)) continue;
                    // Framework facades can forward types to CoreLib.
                    if (framework && source != "System.Private.CoreLib" && source != loaded.Name
                        && def.M == Types.GetValueOrDefault("System.Object")?.M
                        && string.IsNullOrEmpty(loaded.CultureName)
                        && FrameworkReference(loaded.Name!, Convert.ToHexString(loaded.GetPublicKeyToken() ?? [])))
                        continue;
                }
                AmbiguousStorage.Add(name);
            }
        foreach (Module m in modules)
            foreach (var h in m.R.MethodDefinitions)
            {
                var md0 = m.R.GetMethodDefinition(h);
                var body0 = md0.RelativeVirtualAddress;
                if (body0 == 0)
                    continue;
                BlobReader il;
                try
                {
                    var body = m.Pe.GetMethodBody(body0);
                    IlDecoder.ValidateBody(m.R, md0, body);
                    il = body.GetILReader();
                }
                catch (BadImageFormatException e)
                {
                    // The token identifies the method even if the signature
                    // itself is malformed or two overloads print alike.
                    string id = $"{m.Name} 0x{MetadataTokens.GetToken(h):x8}";
                    try
                    {
                        id += " " + Key(m.TypeName(md0.GetDeclaringType()), m.R.GetString(md0.Name),
                            md0.DecodeSignature(new TypeText(m), null));
                    }
                    catch (BadImageFormatException) { }
                    throw new BadImageFormatException($"{id}: {e.Message}", e);
                }
                // A static constructor's stores to its own type's fields
                // are its initial values (Proof.Statics), not a change.
                bool cctor = m.R.GetString(md0.Name) == ".cctor";
                string own = m.TypeName(md0.GetDeclaringType()) + "::";
                foreach (var (field, load, store) in Proof.StoredStatics(m, il))
                    if (!(cctor && field.StartsWith(own, StringComparison.Ordinal) && field.IndexOf("::", own.Length, StringComparison.Ordinal) < 0))
                    {
                        if (field.Contains("/<>O::<", StringComparison.Ordinal))
                        {
                            if (!MethodGroupSites.TryGetValue(field, out var sites))
                                MethodGroupSites[field] = sites = new();
                            sites.Add((m, body0, load, store));
                        }
                        if (StoredStatics.Add(field))
                            SoleStaticWriter[field] = (m, h);
                        else
                        {
                            ReassignedStatics.Add(field);
                            if (SoleStaticWriter.GetValueOrDefault(field) != (m, h))
                                SoleStaticWriter.Remove(field);
                        }
                    }
                // One a static constructor makes counts as made outside unless
                // that is its own type's, or that of a type it is nested in
                // (Proof.Singletons collects only those).
                string self = own[..^2];
                foreach (string type in Proof.Made(m, il, md0.GetDeclaringType()))
                    // (its own, or one nested in it directly: a union's
                    // cases, which Singletons reads up to the union)
                    if (!cctor || type != self && !(type.StartsWith(self + "/", StringComparison.Ordinal) && type.IndexOf('/', self.Length + 1) < 0))
                        MadeOutsideCctors.Add(type);
                bool ctor = m.R.GetString(md0.Name) == ".ctor";
                StoredExisting.UnionWith(Proof.StoredFields(m, il, existing: true));
                foreach (string field in Proof.StoredFields(m, il))
                    if (!(ctor && field.StartsWith(own, StringComparison.Ordinal) && field.IndexOf("::", own.Length, StringComparison.Ordinal) < 0))
                    {
                        if (!StoredOutsideCtors.Add(field)) AutoInitFields.Remove(field);
                        else if (Proof.AutoInitStore(m, h, md0, field)) AutoInitFields.Add(field);
                    }
            }
        var core = Types.GetValueOrDefault("System.Object")?.M;
        if (core != null && identities.TryGetValue(core, out var identity) &&
            identity.Name == "System.Private.CoreLib" && string.IsNullOrEmpty(identity.CultureName) &&
            FrameworkReference(identity.Name, Convert.ToHexString(identity.GetPublicKeyToken() ?? [])))
            FrameworkCoreVersion = identity.Version;
        foreach (Module m in modules)
        {
            var pointers = new HashSet<string>();
            var types = new TypeText(m, pointers);
            bool fsharpCore = m != Specs && m.ShimTarget == null && m.R.IsAssembly &&
                m.R.StringComparer.Equals(m.R.GetAssemblyDefinition().Name, "FSharp.Core") &&
                Convert.ToHexString(identities[m].GetPublicKeyToken() ?? []) == "B03F5F7F11D50A3A";
            // The same local signature can mean different things in methods
            // with different constraints. Bind pointer targets at each use.
            void Pointers(TypeDefinitionHandle owner, MethodDefinitionHandle method, string site)
            {
                foreach (string target in pointers)
                {
                    if (m == core && m != Specs && target.Contains('!')) continue;
                    if (Proof.UnmanagedParameter(m, owner, method, target))
                        UnmanagedPointerSite ??= site;
                    else
                        Reinterpreted.TryAdd(target, site);
                }
                pointers.Clear();
            }
            foreach (var fh in m.R.FieldDefinitions)
            {
                var field = m.R.GetFieldDefinition(fh);
                field.DecodeSignature(types, null);
                if (pointers.Count > 0)
                    Pointers(field.GetDeclaringType(), default, m.TypeName(field.GetDeclaringType()) + "::" + m.R.GetString(field.Name));
            }
            foreach (var h in m.R.MethodDefinitions)
            {
                var md = m.R.GetMethodDefinition(h);
                string owner = m.TypeName(md.GetDeclaringType());
                string name = m.R.GetString(md.Name);
                // These two FSharp.Core intrinsics declare an open T* even
                // when the application never uses a pointer. Exclude only
                // their declarations. Still inspect bodies and local types.
                bool intrinsic = fsharpCore && owner == "Microsoft.FSharp.NativeInterop.NativePtrModule" &&
                    name is "OfILSigPtrInlined" or "ToILSigPtrInlined" &&
                    Key(owner, name, md.DecodeSignature(new TypeText(m), null)) is
                        "Microsoft.FSharp.NativeInterop.NativePtrModule::OfILSigPtrInlined(!!0*)IntPtr`1" or
                        "Microsoft.FSharp.NativeInterop.NativePtrModule::ToILSigPtrInlined(IntPtr)!!0*`1";
                var sig = md.DecodeSignature(intrinsic ? new TypeText(m) : types, null);
                string key = Key(owner, name, sig);
                if (key == SingleBitsKey || owner is "System.Threading.CancellationToken" or "System.OperationCanceledException"
                    || owner.StartsWith("System.Threading.Tasks.Task", StringComparison.Ordinal)
                    || owner.StartsWith("System.Runtime.CompilerServices.AsyncTask", StringComparison.Ordinal)
                    || owner.StartsWith("System.Runtime.CompilerServices.TaskAwaiter", StringComparison.Ordinal)
                    || owner.StartsWith("System.Runtime.CompilerServices.YieldAwaitable", StringComparison.Ordinal))
                    if (!_scopedDefinitions.TryAdd((m, key), new(m, h, key))) _scopedDefinitions[(m, key)] = null;
                if (!_byKey.TryAdd(key, new MethodRef(m, h, key)))
                {
                    if (!_ambiguous.TryGetValue(key, out var owners))
                        _ambiguous[key] = owners = [_byKey[key].M.Name];
                    owners.Add(m.Name);
                }
                if (md.RelativeVirtualAddress == 0)
                {
                    if (pointers.Count > 0) Pointers(md.GetDeclaringType(), h, owner + "::" + name);
                    continue;
                }
                var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
                var locals = body.LocalSignature.IsNil ? ImmutableArray<string>.Empty :
                    m.R.GetStandaloneSignature(body.LocalSignature).DecodeLocalSignature(types, null);
                foreach (string target in Proof.Reinterpreted(m, body.GetILReader(), owner, sig, locals, pointers))
                    foreach (string actual in Proof.ReinterpretTargets(m, h, target))
                        Reinterpreted.TryAdd(actual, owner + "::" + name);
                if (pointers.Count > 0) Pointers(md.GetDeclaringType(), h, owner + "::" + name);
            }
        }
        ReadTrustedContracts();
    }

    public MethodRef? TaskDefinition(Module owner, string key) => _scopedDefinitions.GetValueOrDefault((owner, key));

    public List<MethodRef> Overloads(string name) => _byKey
        .Where(k => k.Key.StartsWith(name + "(", StringComparison.Ordinal) && !_ambiguous.ContainsKey(k.Key)).Select(k => k.Value).ToList();

    public MethodRef? ByKey(string key) => _ambiguous.ContainsKey(key) ? null : _byKey.GetValueOrDefault(key);

    public static string Key(string type, string name, MethodSignature<string> sig)
        => $"{type}::{name}({string.Join(",", sig.ParameterTypes)}){sig.ReturnType}"
           + (sig.GenericParameterCount > 0 ? "`" + sig.GenericParameterCount : "");

    // The callee of a call token: its definition (if in the assemblies given),
    // its key (for the calls handled by name), the type arguments of its
    // generic type (Span<T>'s T) and its own (Unsafe.Add<T>'s T), as written
    // at the call: they may name the caller's own (!!0).
    internal Callee ResolveMethod(Module m, EntityHandle token) => ResolveMethod(m, ReadCall(m, token));

    // Keep the signature and resolution scope available even when lookup fails.
    internal readonly record struct CallReference(string Key, MethodSignature<string> Signature,
        string[] TypeArgs, string[] MethodArgs, MethodDefinitionHandle? Local, Module? LocalOwner,
        AssemblyReferenceHandle Assembly, string? AssemblyName);

    internal static CallReference ReadCall(Module m, EntityHandle token)
    {
        string[] methodArgs = [];
        if (token.Kind == HandleKind.MethodSpecification)
        {
            var spec = m.R.GetMethodSpecification((MethodSpecificationHandle)token);
            methodArgs = spec.DecodeSignature(new TypeText(m), null).ToArray();
            token = spec.Method;
        }
        string type, name;
        MethodSignature<string> sig;
        MethodDefinitionHandle? local = null;
        string? referencedAssembly = null;
        AssemblyReferenceHandle reference = default;
        Module? localOwner = null;
        if (token.Kind == HandleKind.MethodDefinition)
        {
            // A method of this assembly: that one, whatever others define.
            local = (MethodDefinitionHandle)token;
            var md = m.R.GetMethodDefinition(local.Value);
            type = m.TypeName(md.GetDeclaringType());
            name = m.R.GetString(md.Name);
            sig = md.DecodeSignature(new TypeText(m), null);
        }
        else if (token.Kind == HandleKind.MemberReference)
        {
            var mr = m.R.GetMemberReference((MemberReferenceHandle)token);
            type = m.TypeName(mr.Parent);
            name = m.R.GetString(mr.Name);
            sig = mr.DecodeMethodSignature(new TypeText(m), null);
            EntityHandle owner = mr.Parent;
            if (owner.Kind == HandleKind.TypeSpecification)
            {
                // A call on a constructed type (Span<T>, List<T>) still
                // names the assembly of its generic type definition.
                var blob = m.R.GetBlobReader(m.R.GetTypeSpecification((TypeSpecificationHandle)owner).Signature);
                if (blob.ReadSignatureTypeCode() == SignatureTypeCode.GenericTypeInstance
                    && blob.ReadSignatureTypeCode() == SignatureTypeCode.TypeHandle)
                    owner = blob.ReadTypeHandle();
            }
            if (owner.Kind == HandleKind.TypeDefinition)
                localOwner = m;
            while (owner.Kind == HandleKind.TypeReference)
                owner = m.R.GetTypeReference((TypeReferenceHandle)owner).ResolutionScope;
            if (owner is { Kind: HandleKind.AssemblyReference } scope)
            {
                reference = (AssemblyReferenceHandle)scope;
                referencedAssembly = m.R.GetString(m.R.GetAssemblyReference(reference).Name);
            }
        }
        else
            throw new Unsupported("a call through " + token.Kind);
        // A member of a generic type instance (Span`1<Byte>): the key names
        // the generic type, as its definition does.
        string[] typeArgs = [];
        // (Only a '<' after the arity, `1: C# names its closures <>c__...)
        if (GenericArgsAt(type) is >= 0 and int lt)
        {
            typeArgs = SplitArgs(type[(lt + 1)..^1]);
            type = type[..lt];
        }
        return new(Key(type, name, sig), sig, typeArgs, methodArgs, local, localOwner, reference, referencedAssembly);
    }

    Callee ResolveMethod(Module m, CallReference call)
    {
        var (key, sig, typeArgs, methodArgs, local, localOwner, reference, referencedAssembly) = call;
        if (local is { } own)
            return new(new MethodRef(m, own, key), key, typeArgs, methodArgs, sig, sig.Header.IsInstance, LocalOwner: m);
        MethodRef? definition;
        if (key == SingleBitsKey)
        {
            var owner = localOwner ?? ResolveSingleBitsOwner(m, reference);
            definition = owner == null ? null : _scopedDefinitions.GetValueOrDefault((owner, key));
        }
        else if (_ambiguous.TryGetValue(key, out var owners))
        {
            // The Zero SDK ships its own task implementation alongside CoreLib.
            // Only resolve duplicates with an explicit, unique SDK owner.
            if (ZeroDotnetDirectory is { Length: > 0 })
            {
                var owner = localOwner;
                if (referencedAssembly is "ZeroLib" or "ZeroLib.Net")
                {
                    var modules = Modules.Where(x => x.R.IsAssembly &&
                        x.R.StringComparer.Equals(x.R.GetAssemblyDefinition().Name, referencedAssembly)).ToArray();
                    if (modules.Length == 1) owner = modules[0];
                }
                if (owner != null && TaskDefinition(owner, key) is { } task)
                    return new(task, key, typeArgs, methodArgs, sig, sig.Header.IsInstance, referencedAssembly, localOwner);
            }
            throw new Unsupported($"a call to {key}, which more than one assembly defines ({string.Join(", ", owners.Order(StringComparer.Ordinal))})");
        }
        else definition = _byKey.GetValueOrDefault(key);
        // A matching signature cannot grant the policy of another assembly.
        // Check before substituting a witness or dispatching an opaque call.
        if (definition is { } found && Trust.HasRule(found) && localOwner != found.M
            && (referencedAssembly == null || referencedAssembly != (found.M.ShimTarget?.Name ?? found.M.AssemblyName)))
        {
            bool facade = referencedAssembly is "System.Runtime" or "netstandard" or "mscorlib"
                && Types.GetValueOrDefault("System.Object")?.M == found.M;
            if (!facade) throw new Unsupported("assembly mismatch for trust target " + key);
        }
        return new(definition, key, typeArgs, methodArgs, sig, sig.Header.IsInstance, referencedAssembly, localOwner);
    }
}

sealed record Callee(MethodRef? Def, string Key, string[] TypeArgs, string[] MethodArgs, MethodSignature<string> Sig, bool HasThis, string? ReferencedAssembly = null, Module? LocalOwner = null)
{
    // A contract can replace the definition we execute, but call checks
    // observe the method named by the original IL instruction.
    public MethodRef? CallTarget { get; init; } = Def;
    public bool TrustedInstance { get; init; }
    public bool TrustedTask { get; init; }
    public bool TrustedValueTask { get; init; }
    public MethodRef RequireDefinition() => Def ?? throw new Unsupported("unresolved method: " + Key);
}

// ---------------------------------------------------------------- terms

enum NumberKind { Bits, Float, Decimal }

// A bit-vector value of Width bits (or a decimal in 10^-28 units), as SMT-LIB
// text, with its value when it is a constant. Bool is set for the 0/1 that a
// comparison pushes, so a branch on it tests the comparison itself.
//
// A span, a ref or a span held by address (the receiver of a span's own
// member) has Width 0 and its parts in Span, Ref or Held.
sealed record Val(string Smt, int Width, ulong? K, Cond? Bool = null, SpanV? Span = null, RefV? Ref = null, HeldV? Held = null, Cond? Null = null, ObjV? Obj = null, DelegateV? Del = null, Closure? Clo = null, NumberKind Number = NumberKind.Bits)
{
    public Proof.SetupStep? Response { get; init; }
    public Proof.ArgumentPattern? Pattern { get; init; }
    public SegmentV? Segment { get; init; }
    public Proof.ScoreExpression? Scores { get; init; }
    public Val? GridRow { get; init; }
    // A native pointer derived from a scalar stack slot may be offset
    // and dereferenced, but cannot be used as the numeric address.
    public bool StackPointer { get; init; }
    // An opaque handler value. The empty string denotes a failed type test.
    public string? CaughtType { get; init; }
    public Val? Awaited { get; init; }
    public string? TaskFailure { get; init; }
    public AsyncWorkflow? Workflow { get; init; }
    public bool IsAsyncMarker { get; init; }
    public Cond? Cancellation { get; init; }
    public ImmutableArray<Val> ConcurrentResults { get; init; }
    public RowV? Row { get; init; }
    public Interpolation? Format { get; init; }
    public LinqQuery? Query { get; init; }
    public FormattedNumber? Formatted { get; init; }
    public InterpolatedText? Handler { get; init; }
    public ImmutableArray<Val> Pieces { get; init; }
    public Val? OffsetTicks { get; init; }
    public CalendarParts? Calendar { get; init; }
    public Cond? NullablePresence { get; init; }
    public PredicateSource? Sequence { get; init; }
    public StringSequence? Strings { get; init; }
    // Only the two read-only framework singletons. The page distinguishes
    // them even across a branch. User encodings never get this marker.
    public Val? SharedEncodingPage { get; init; }
    public ListV? List { get; init; }
    public ListArray? Copy { get; init; }
    public CaseV? Case { get; init; }
    public ChoiceV? Choice { get; init; }
    // Unchecked IL arithmetic shares opcodes between signed and unsigned values.
    public IntegerView View { get; init; }
    public TableRef? Table { get; init; }
    public OptionV? Option { get; init; }
    public Val? Some => Option?.Payload;
    public ImmutableStack<Val>? Items { get; init; }
    // An array or object reference: when it is null (Null; none: never).
    // The null literal itself is a Val of its own, Smt "null".
    public bool IsNullLiteral => Smt == "null" && Span is null && Ref is null;
    public override string ToString() => Smt;
}

// A span: a region of memory, where it starts in it (bytes, 64 bits), its
// length (elements, 32 bits) and the size of an element. Id: a whole
// string's id (Proof.StringOf), when it has one.
sealed record SpanV(int Mem, Val Start, Val Length, int ElemBytes, Val? Id = null);

// The object C# makes for a lambda's captured variables, kept as its
// values, not in memory: each field is written once, where the method
// starts, and only read after (a second write is refused).
sealed class Closure(string type, int depth)
{
    // Until its first use, a generated Zero closure can live solely in
    // the creating method's locals and rewritten exception frame.
    public Frame? UnusedIn;
    public readonly string Type = type;
    public readonly int Depth = depth;
    public readonly Dictionary<string, Val> Fields = new();
    public (Val Receiver, Val First, string Type)? Bound { get; init; }
}

// A delegate (a lambda): the method it calls and its target (the closure
// object; null for a static method). ldftn's pointer is one without target.
sealed record DelegateV(Val? Target, MethodRef Fn);

// A ref (managed pointer): a region and a byte offset in it (64 bits).
sealed record RefV(int Mem, Val Offset);

// An object reference that is one of several objects: Smt is its id (32
// bits, 0 for null), Regions the objects it can be. A use that needs the
// object (a field, a type test, a virtual call) splits the path, one per
// object; Beyond, when set, says it can also be an object not modelled (more
// of a type than Proof.PoolLimit), which fails the path that reaches it.
// A Val with Ref set as well is one of those paths: that object, Smt the
// id it was told apart by.
// Type: the declared type it was read as (a class derived from it, or one
// that implements it, at run time).
sealed record ObjV(int[] Regions, string? Beyond = null, string? Type = null, bool NonNullElements = false,
    bool IdentityOnly = false, bool DefaultComparer = false);

// The address of an argument or local that holds a span.
sealed record HeldV(bool IsArg, int Index)
{
    // An immutable array in a field, read when a member uses the address.
    // It is no local, so its Index is -1.
    public (RefV At, Slot Slot, string Name)? Field { get; init; }
    // That field in one of two objects, as an unresolved condition says.
    public (Cond If, HeldV Then, HeldV Else)? Either { get; init; }
}

// Memory: a region's bytes are a function from a 64-bit offset to a byte,
// one function per version (Smt.MemFn); Size is how many bytes it holds.
// Logical: an object's or struct's fields, laid out one after another with
// no padding (LayoutOf), not as the target lays them out: what reads it by
// field is right, what reads it by address (Unsafe) would not be.
// Exact: an object of exactly Fields.Type (one made by new, or one of a
// closed hierarchy's cases), not of a type derived from it. PreExisting: an
// object there before the spec ran (an input, or one reached from one).
// ArrayOf: a whole array's element type, as arrays match (ArrayElem), and
// ArrayLen its length: an array a field can hold (Proof.ArrayFrom).
sealed record Region(string Name, Val Size, bool IsObject = false, bool Logical = false, Layout? Fields = null, bool Exact = false, bool PreExisting = false,
    string? ArrayOf = null, Val? ArrayLen = null, int ElemBytes = 0, bool SharedEmpty = false)
{
    public IteratorSource? Iterator { get; init; }
    public Layout RequireLayout() => Fields ?? throw new Unsupported("missing layout for " + Name);
}

sealed record Cond(string Smt, bool? K)
{
    public static readonly Cond True = new("true", true);
    public static readonly Cond False = new("false", false);
}

// How a local or an argument of this type is kept: its width on the IL stack
// and the bits it holds there. Kind 'S' is a span (of ElemBytes elements),
// 'r' a ref; both have StackWidth 0.
sealed record Slot(int StackWidth, int Bits, bool Signed, char Kind = 's', int ElemBytes = 0, NumberKind Number = NumberKind.Bits)
{
    public string? Why { get; init; }   // the type, for a slot the check can't model
    // The struct, class or enum it holds, by name (fields and names in
    // counterexamples); a class's slot is a ref ('r') to its object.
    public string? Type { get; init; }
    public string RequireType() => Type ?? throw new Unsupported("missing type for slot " + Kind);
    public string? Elem { get; init; }  // an array or span's element type
    // A field holding an object: its declared nullness (Module.FieldNullness).
    public byte Nullness { get; init; }
    public (int Index, bool Annotated)? FieldParameter { get; init; }
    public CaseStorage? Cases { get; init; }
    public bool NonNullElements { get; init; }
    // A field of a class no model describes (OpaqueFields.cs).
    public bool DefaultComparer { get; init; }
    public bool Opaque { get; init; }
}

// A struct's or a class's fields: each at its byte offset, as the slot it
// is kept in. A struct's value is its bytes (Size of them) as one number.
sealed record Layout(string Type, int Size, bool IsValueType, List<(string Name, int Offset, Slot Slot)> Fields);

sealed partial class Smt
{
    public readonly StringBuilder Defs = new();
    // Each ForAll/Exists: its name, variable, bounds. QuantifierHints gives
    // each one's instances at every witness and every bound: facts that
    // are true whatever the quantifier's value (an instance of a forall
    // that holds), which Z3 doesn't always find by itself.
    public readonly List<(string Name, string Q, string Lo, string Hi, bool Exists, string Real)> Quantifiers = new();
    public readonly List<(string Q, string Term, string Access)> WitnessIndices = new();
    // Bound the cost of expanding a path predicate at concrete accesses.
    // Keep one extra entry to detect overflow. Even a partial set of indices
    // can help induction, since an interior loop index may be absent from
    // the shared witnesses and bounds.
    public const int MaxAccessIndices = 16;
    readonly HashSet<string> _accessIndices = new();
    // Repeated reads of i + 1 can have different SMT names. Count a
    // repeated offset once so later loops still get instantiation points.
    readonly Dictionary<string, string> _indexOffsets = new();
    readonly HashSet<string> _seenOffsets = new();
    public void NoteAccess(string index)
    {
        if (_accessIndices.Count <= MaxAccessIndices &&
            (!_indexOffsets.TryGetValue(index, out var offset) || _seenOffsets.Add(offset)))
            _accessIndices.Add(index);
    }
    // Try reads from the same range before expanding every predicate
    // at every array access. The key is a heuristic. Only unsat counts,
    // and the later shared query still uses all recorded indices.
    readonly Dictionary<string, HashSet<string>> _rangeAccesses = new();
    public bool HasRangeAccesses => _rangeAccesses.Count != 0;
    public void RangeAccess(string upper, Val index)
    {
        NoteAccess(index.Smt);
        if (!_rangeAccesses.TryGetValue(upper, out var at)) _rangeAccesses[upper] = at = new();
        if (at.Count < MaxAccessIndices) at.Add(index.Smt);
    }
    public bool TryLocalInstances(bool loop) => !MixedTheory && !Nested &&
        (Quantifiers.Count >= 4 && _accessIndices.Count <= MaxAccessIndices ||
         loop && Quantifiers.Count > 0 && _accessIndices.Count > 0);
    public readonly List<string> SumIndices = new();
    public readonly List<string> ArrayIndices = new();
    public readonly List<string> ExtremumIndices = new();
    public string QuantifierHints(bool witnessesOnly = false, HashSet<string>? path = null, HashSet<string>? goals = null, string? predicateIndex = null, bool byRange = false,
        IEnumerable<string>? accesses = null, HashSet<string>? omit = null)
    {
        // For a single obligation, try just the witnesses of the predicates
        // being checked. Instantiate the path's predicates at these indices,
        // their neighbours (a[k+1], etc.) and actual array accesses.
        var witnesses = Quantifiers.Where(x => goals == null || goals.Contains(x.Name)).ToList();
        var points = witnessesOnly ? Quantifiers.Select(x => $"w_{x.Q}").ToList() : goals == null
            ? Quantifiers.SelectMany(x => new[] { $"w_{x.Q}", x.Lo, $"(bvsub {x.Hi} #x00000001)" })
                .Concat(Quantifiers.Count > 1 ? WitnessIndices.Select(i => i.Term) : []).Concat(SumIndices).Concat(ArrayIndices)
                .Concat(ExtremumIndices).Concat(ExtremumIndices.Count == 0 ? [] : _accessIndices.Take(MaxAccessIndices))
                .Distinct().ToList()
            : witnesses.Select(x => $"w_{x.Q}")
                .Concat(WitnessIndices.Where(i => witnesses.Any(x => x.Q == i.Q)).Select(i => i.Term))
                .Concat(accesses ?? (byRange ? [] : _accessIndices.Take(MaxAccessIndices))).Distinct().ToList();
        // Safety of a predicate body is checked at its own arbitrary
        // index, independently of the witness for a false universal.
        if (predicateIndex != null)
        {
            points.Add(predicateIndex);
            // A guard such as scores[order[i-1]] also needs the bounds
            // for order at i-1, evaluated at this index rather than w.
            points.AddRange(WitnessIndices.Where(i => i.Q == predicateIndex).Select(i => i.Access));
        }
        var sb = new StringBuilder();
        foreach (var x in witnesses)
        {
            sb.Append($"(declare-const w_{x.Q} (_ BitVec 32))\n");
            if (omit?.Contains(x.Name) == true) continue;
            sb.Append(x.Exists
                ? $"(assert (=> {x.Name} (each_{x.Q} w_{x.Q})))\n"
                : $"(assert (=> (not {x.Name}) (not (each_{x.Q} w_{x.Q}))))\n");
        }
        // To disprove an existential goal, even the index just accessed
        // must fail its predicate. Try that instance in the local query.
        foreach (var x in Quantifiers.Where(x => omit?.Contains(x.Name) != true &&
            (path == null || path.Contains(x.Name) || x.Exists && goals?.Contains(x.Name) == true)))
            foreach (string t in byRange && _rangeAccesses.TryGetValue(x.Hi, out var at) ? points.Union(at) : points)
                sb.Append(x.Exists
                    ? $"(assert (=> (not {x.Name}) (not (each_{x.Q} {t}))))\n"
                    : $"(assert (=> {x.Name} (each_{x.Q} {t})))\n");
        return sb.ToString();
    }
    public string ShiftedHints() => string.Concat(
        from x in Quantifiers
        from y in Quantifiers
        from move in new[] { "bvsub", "bvadd" }
        let at = $"(each_{x.Q} ({move} w_{y.Q} #x00000001))"
        select x.Exists ? $"(assert (=> (not {x.Name}) (not {at})))\n" : $"(assert (=> {x.Name} {at}))\n");

    // ackermannize_bv gives up (unknown) past 1000 lemmas: a ForAll's
    // instances read memory at many indices, each read one more.
    public bool MixedTheory;
    const string BitBlast = "(using-params ackermannize_bv :div0_ackermann_limit 100000000) bit-blast sat";
    // Simplify byte stores and loads first so a struct field read exposes
    // the original choice. Hoist it out of subsequent operations so
    // repeated predicates share the terms already tested on each branch.
    // Many independent choices can expand exponentially. Bound just the
    // rewrite and try the Boolean structure before solving the arithmetic.
    // If the branch facts alone do not decide it, use the full SMT goal.
    bool _floatChoice;
    // Every change to a list adds a function of an index. Turning each pair of reads into
    // bits first can use up the memory before the search begins.
    public bool ItemFunctions;
    public string CheckSat => ItemFunctions ? "(check-sat)" : !MixedTheory ? $"(check-sat-using (then simplify {BitBlast}))"
        : _floatChoice && !Nested && Quantifiers.Count == 0
            ? "(check-sat-using (then (or-else (try-for (then simplify blast-term-ite) 100) skip) " +
              "(or-else (try-for (then simplify sat fail-if-undecided) 100) smt)))"
            : "(check-sat)";
    public const string CheckInstances = $"(check-sat-using (then simplify propagate-values solve-eqs {BitBlast}))";
    // A histogram slot or an Int32 endpoint occupies four bytes. Reduce
    // scaled indices to concatenations before comparing byte addresses.
    public const string CheckScaledIndices = $"(check-sat-using (then (using-params simplify :mul2concat true) propagate-values solve-eqs {BitBlast}))";
    // A quantifier inside another's body: no Boolean stands for it, so the
    // quantifier-free first round can't be asked.
    public bool Nested;
    int _next;

    // Constants are folded in a ulong, so only up to 64 bits; a wider one
    // (checked arithmetic works at twice the width) is left to Z3.
    public static Val Const(ulong k, int w) { k = ConstantEvaluator.Normalize(k, w); return new($"(_ bv{k} {w})", w, w <= 64 ? k : null); }

    // Leave the bit-vector-only tactic for queries without FP or Int terms.
    public string Term(string sort, string expr)
    {
        MixedTheory = true;
        string name = "t" + _next++;
        Defs.Append($"(define-fun {name} () {sort} {expr})\n");
        return name;
    }

    public Val DecimalValue(string expr) => new(Term("Int", expr), 128, null, Number: NumberKind.Decimal);

    // Concurrent schedules often rebuild exactly the same symbolic
    // memory or expression. Share only definitions, never fresh inputs.
    Dictionary<(string Sort, string Args, string Body), string>? _definitions;
    public bool SharesDefinitions => _definitions != null;
    public void ShareDefinitions() => _definitions = new();

    public bool RecordHead;
    // Hints for case splits only. A comparison need not hold on every path.
    public List<string> LiteralTests { get; } = new();
    public ProductQuery? Products { get; private set; }

    string Define(string prefix, string sort, string args, string body, ProductTerm? binary = null, string? operation = null, int width = 0)
    {
        var key = (sort, args, body);
        if (_definitions != null && _definitions.TryGetValue(key, out var known)) return known;
        string n = prefix + _next++;
        Defs.Append($"(define-fun {n} {args} {sort} ");
        if (operation != null) _variableOperations.Add((Defs.Length, operation, width));
        if (binary is { } term)
            (Products ??= new()).Record(Defs.Length + 1, n, term); // after the opening parenthesis
        Defs.Append(body).Append(")\n");
        _definitions?.Add(key, n);
        return n;
    }

    public Val Name(string expr, int w) => new(Define("t", $"(_ BitVec {w})", "()", expr), w, null);

    public Cond Name(string expr) => new(Define("c", "Bool", "()", expr), null);

    // A version of a region's memory: a function of the offset `a`.
    public string MemFn(string body) => Define("m", "(_ BitVec 8)", "((a (_ BitVec 64)))", body);

    // A value of `bits` bits for every index i.
    public string ItemFn(int bits, string body) => Define("items", $"(_ BitVec {bits})", "((i (_ BitVec 32)))", body);

    public string FreshMem(string name)
    {
        Defs.Append($"(declare-fun {name} ((_ BitVec 64)) (_ BitVec 8))\n");
        return name;
    }

    public Val Fresh(string name, int w)
    {
        Defs.Append($"(declare-const {name} (_ BitVec {w}))\n");
        return new(name, w, null);
    }

    public Cond And(Cond a, Cond b)
        => SymbolicRules.FoldAnd(a.K == false, b.K == false, a.K == true, b.K == true) switch
        {
            BooleanFold.Constant => Cond.False,
            BooleanFold.Left => a,
            BooleanFold.Right => b,
            _ => Name($"(and {a.Smt} {b.Smt})")
        };

    public Cond Or(Cond a, Cond b)
        => SymbolicRules.FoldOr(a.K == false, b.K == false, a.K == true, b.K == true) switch
        {
            BooleanFold.Constant => Cond.True,
            BooleanFold.Left => a,
            BooleanFold.Right => b,
            _ => Name($"(or {a.Smt} {b.Smt})")
        };

    public Cond Not(Cond a) => a.K is bool k ? (k ? Cond.False : Cond.True) : Name($"(not {a.Smt})");

    // A span, string or ref that is one of two in different memory.
    public static readonly Val Mixed = new("mixed", 0, null);

    public Cond FreshBool(string name)
    {
        Defs.Append($"(declare-const {name} Bool)\n");
        return new(name, null);
    }

    // When a value is null: the literal always, an array or object when its
    // Null says so, anything else never.
    public static Cond NullOf(Val v) => v.IsNullLiteral ? Cond.True : v.Null ?? Cond.False;

    // An object reference's id and the objects it can be (Proof's, which
    // knows the regions); null for a value that isn't one.
    public required Func<Val, Val?> ObjectId;
    // A string's id (null for a value that isn't one with an id), and the
    // string of an id: two strings meet as the string of either's id.
    public required Func<Val, Val?> StringId;
    public required Func<Val, Val> StringOf;
    public required Func<Cond, SpanV, SpanV, Val> JoinStringText;
    // Off in a ForAll's lambda: a joined string's facts would depend on its
    // index (two strings meet as Mixed there, unusable, as before).
    public bool JoinStrings = true;
    public required Func<Cond, Val, Val, Val> JoinCollections;
    public required Func<Val, int[]> ObjectRegions;
    // An array reference, or a span of a whole array (Proof.ArrayRefOf):
    // its id, its arrays and kind; null for anything else.
    public required Func<Val, (Val Id, int[] Regions, string? Kind)?> ArrayRefOf;

    public Val Ite(Cond c, Val a, Val b)
    {
        if (c.K is bool k)
            return k ? a : b;
        // One value on both sides: itself (a made string keeps its identity).
        // By reference: two Substrings alike are two strings.
        if (ReferenceEquals(a, b))
            return a;
        // Matchers and setup steps use ordinary scalar and string placeholders.
        // Equal placeholders say nothing about which pattern or response applies.
        if (!ReferenceEquals(a.Pattern, b.Pattern))
            throw new Unsupported("different call matchers meet");
        if (!ReferenceEquals(a.Response, b.Response))
            throw new Unsupported("different setup responses meet");
        if (a.SharedEncodingPage is { } leftPage && b.SharedEncodingPage is { } rightPage)
            return Mixed with { Null = Cond.False, SharedEncodingPage = Ite(c, leftPage, rightPage) };
        if (a.Segment != null || b.Segment != null)
            throw new Unsupported("different array segments meet");
        // With a common domain the branch can select the scoring function.
        // Never merge different sources by their shared SMT placeholder.
        if (a.Scores is Proof.WindowScores yes && b.Scores is Proof.WindowScores no && yes.Windows == no.Windows)
            return a with { Scores = new Proof.WindowScores(yes.Windows, ch => Ite(c, yes.Weight(ch), no.Weight(ch))) };
        if (a.Scores != null || b.Scores != null)
            throw new Unsupported("different score sources meet");
        if (a.GridRow != null || b.GridRow != null)
            throw new Unsupported("different integer grid rows meet");
        if (a.OffsetTicks != null || b.OffsetTicks != null)
        {
            Val utc = Ite(c, a with { OffsetTicks = null }, b with { OffsetTicks = null });
            return utc with { OffsetTicks = a.OffsetTicks != null && b.OffsetTicks != null
                ? Ite(c, a.OffsetTicks, b.OffsetTicks) : null };
        }
        if (a.Format != null || b.Format != null)
            throw new Unsupported("different F# interpolation captures meet");
        if (a.IsAsyncMarker || b.IsAsyncMarker)
            throw new Unsupported("different F# async markers meet");
        if (a.Workflow != null || b.Workflow != null)
            throw new Unsupported("different F# async workflows meet");
        if (a.Awaited != null || b.Awaited != null)
            throw new Unsupported("different tasks meet");
        if (ReferenceEquals(a, Proof.UnknownToken) || ReferenceEquals(b, Proof.UnknownToken))
            return a.Cancellation != null || b.Cancellation != null
                ? Proof.UnknownToken : throw new Unsupported("a cancellation token meets another value");
        if (a.Cancellation != null || b.Cancellation != null)
        {
            if (a.Cancellation is not { } left || b.Cancellation is not { } right)
                throw new Unsupported("a cancellation token meets another value");
            return a with { Cancellation = Or(And(c, left), And(Not(c), right)) };
        }
        if (a.StackPointer || b.StackPointer)
            throw new Unsupported("merging native stack addresses");
        if (a.Copy != null || b.Copy != null)
            throw new Unsupported("different array copies meet");
        if (a.Sequence != null || b.Sequence != null)
            throw new Unsupported("different sequence sources meet");
        if (a.Strings != null || b.Strings != null)
            throw new Unsupported("different string lists or arrays meet");
        if (a.Row != null || b.Row != null)
        {
            if (a.Row is { Members: null, Union: null } left && b.Row is { Members: null, Union: null } right && left.Layout == right.Layout)
                return a with { Row = new(left.Layout, Ite(c, left.Fields, right.Fields)),
                    Null = Or(And(c, NullOf(a)), And(Not(c), NullOf(b))) };
            if (a.Row is { Union: { } u } x && b.Row is { Union: { } v } y && x.Layout == y.Layout)
            {
                var tag = Or(And(c, u.Tag), And(Not(c), v.Tag));
                return a with { Row = new(x.Layout, Ite(c, x.Fields, y.Fields), Union: u with { Tag = tag }),
                    Null = Or(And(c, NullOf(a)), And(Not(c), NullOf(b))) };
            }
            // A zero-initialized reference local is also definitely null.
            if (a.Row == null && NullOf(a).K == true || b.Row == null && NullOf(b).K == true)
                return (a.Row != null ? a : b) with { Null = Or(And(c, NullOf(a)), And(Not(c), NullOf(b))) };
            throw new Unsupported(Proof.RowJoin);
        }
        if (a.List != null || b.List != null || a.Case != null || b.Case != null || a.Choice != null || b.Choice != null
            || a.Table != null || b.Table != null || a.Some != null || b.Some != null || a.Smt == "pair" || b.Smt == "pair")
            return JoinCollections(c, a, b);
        if (a.Items != null || b.Items != null)
            throw new Unsupported("different collection literals meet");
        if (a.Handler != null || b.Handler != null)
            return ReferenceEquals(a.Handler, b.Handler) ? a : throw new Unsupported("different interpolated strings meet");
        if (a.Query != null || b.Query != null)
            return ReferenceEquals(a.Query, b.Query) ? a : throw new Unsupported("two different LINQ queries meet where paths join");
        // Lambdas and closures are values of the prover's, not of the
        // solver's: one lambda met again is itself, two different ones
        // can't be one (their Smt texts alike would hide that).
        if (a.Del is not null || b.Del is not null || a.Clo is not null || b.Clo is not null)
            return a.Del == b.Del && ReferenceEquals(a.Clo, b.Clo) ? a
                : throw new Unsupported("two different lambdas (or closures) meet where paths join");
        // References to different objects, or that are one of several: one
        // of either's, told apart by id.
        // Two arrays (or spans of whole arrays) that may be different:
        // one of either's, told apart by id.
        // (null, kind null, meets either: one of several, or null.)
        if (ArrayRefOf?.Invoke(a) is var (aid, ars, ak) && ArrayRefOf(b) is var (bid, brs, bk) && (ak ?? bk) is string kind && (ak ?? kind) == (bk ?? kind)
            && (a.Obj is not null || b.Obj is not null || ak is null || bk is null))
        {
            Val id = a.Obj is not null && b.Obj is not null && a.Smt == b.Smt ? new(a.Smt, 32, null) : Ite(c, aid, bid);
            return new(id.Smt, 0, id.K, Null: Compare("=", id, Const(0, 32)),
                Obj: new(ars.Union(brs).Order().ToArray(), a.Obj?.Beyond ?? b.Obj?.Beyond, kind));
        }
        // (Two arrays, or spans of whole arrays, of different memory, or of
        // one (two inputs that are one array): the same.)
        if (ArrayRefOf?.Invoke(a) is (Val ia2, [int ra], string ka) && ArrayRefOf(b) is (Val ib2, [int rb], string kb) && ka == kb)
        {
            Val id = Ite(c, ia2, ib2);
            return new(id.Smt, 0, id.K, Null: Compare("=", id, Const(0, 32)), Obj: new(ra == rb ? [ra] : [Math.Min(ra, rb), Math.Max(ra, rb)], null, ka));
        }
        if (SymbolicRules.JoinObjectIds(a.Obj != null, b.Obj != null, a.Ref != null, b.Ref != null, a.Ref?.Mem == b.Ref?.Mem))
        {
            Val? ia = ObjectId?.Invoke(a), ib = ObjectId?.Invoke(b);
            if (ia is not null && ib is not null)
            {
                int[] regions = ObjectRegions(a).Union(ObjectRegions(b)).Order().ToArray();
                // Two paths one reference split into: that reference again.
                Val id = a.Obj is not null && b.Obj is not null && a.Smt == b.Smt ? new(a.Smt, 32, null) : Ite(c, ia, ib);
                // A choice of non-null objects is still non-null. Keep that
                // fact when aliases split for a field access and meet again.
                Cond isNull = ia.K != 0 && ib.K != 0 && NullOf(a).K == false && NullOf(b).K == false
                    ? Cond.False : Compare("=", id, Const(0, 32));
                return new(id.Smt, 0, id.K, Null: isNull, Obj: new(regions, a.Obj?.Beyond ?? b.Obj?.Beyond, a.Obj?.Type is string t && t == b.Obj?.Type ? t : null));
            }
            if (a.Obj is not null || b.Obj is not null)
                throw new Unsupported("an object reference meets something that isn't one");
        }
        // Strings of different memory (one an input's, one a literal), or a
        // string and null: the string of either's id.
        // (A literal and null: the literal's span, null as c says, below;
        // its id, when asked, is 0 there.)
        if (SymbolicRules.JoinStringIds(JoinStrings, a.Span?.Id != null || b.Span?.Id != null,
                a.Span?.ElemBytes ?? 0, b.Span?.ElemBytes ?? 0, a.Span != null && a.Span.Mem == b.Span?.Mem)
            && StringId?.Invoke(a) is { } sa && StringId(b) is { } sb)
            return StringOf(Ite(c, sa, sb));
        // null and an array or object: the other one, null when c says so.
        if (a.IsNullLiteral != b.IsNullLiteral && (a.Span ?? (object?)a.Ref ?? b.Span ?? (object?)b.Ref) is not null)
        {
            Val other = a.IsNullLiteral ? b : a;
            return other with { Null = Or(And(c, NullOf(a)), And(Not(c), NullOf(b))) };
        }
        Cond? nul = a.Null is null && b.Null is null ? null : Or(And(c, NullOf(a)), And(Not(c), NullOf(b)));
        // A reference that is one of two, met again: still one of two, null
        // as either side says.
        if (a.Smt == "mixed" || b.Smt == "mixed")
            return (a.Smt == "mixed" || a.IsNullLiteral || a.Span is not null || a.Ref is not null)
                   && (b.Smt == "mixed" || b.IsNullLiteral || b.Span is not null || b.Ref is not null)
                ? Mixed with { Null = Or(And(c, NullOf(a)), And(Not(c), NullOf(b))) }
                : throw new Unsupported("a reference that is one of two meets a value that isn't");
        if (a.Number != b.Number)
            throw new Unsupported("different numeric types meet");
        if (SymbolicRules.ReuseScalar(a.Smt == b.Smt, a.Span != null, a.Ref != null, a.Held != null, b.Held != null))
            return a.View == b.View ? a : a with { View = SymbolicRules.JoinViews(a.View, b.View) };
        if (a.Span is not null || b.Span is not null)
        {
            // A computed string may have no ID. Select its immutable bytes
            // directly. A span over mutable storage must keep its aliasing.
            if (JoinStrings && a.Smt == "string" && b.Smt == "string" &&
                a.Span is { } x && b.Span is { } y && x.Mem != y.Mem)
                return JoinStringText(c, x, y) with { Null = nul };
            if (a.Span is null || b.Span is null || a.Span.Mem != b.Span.Mem || a.Span.ElemBytes != b.Span.ElemBytes)
                return Mixed with { Null = nul };
            // One span on both sides (null where either says): itself.
            if (ReferenceEquals(a.Span, b.Span))
                return a with { Null = nul };
            // (One string on both sides keeps its id.)
            Val? sameId = a.Span.Id is { } ida && b.Span.Id is { } idb && ida.Smt == idb.Smt ? ida : null;
            // Two slices of one string may later meet a third return
            // backed by different storage. Preserve their immutable type.
            string spanKind = a.Smt == "string" && b.Smt == "string" ? "string" : "span";
            return new(spanKind, 0, null, Span: new(a.Span.Mem, Ite(c, a.Span.Start, b.Span.Start),
                Ite(c, a.Span.Length, b.Span.Length), a.Span.ElemBytes, sameId), Null: nul);
        }
        if (a.Ref is not null || b.Ref is not null)
        {
            if (a.Ref is null || b.Ref is null || a.Ref.Mem != b.Ref.Mem)
                return Mixed with { Null = nul };
            return new("ref", 0, null, Ref: new(a.Ref.Mem, Ite(c, a.Ref.Offset, b.Ref.Offset)), Null: nul);
        }
        if (a.Held is not null || b.Held is not null)
            return a.Held == b.Held ? a
                : a.Held is { Index: < 0 } then && b.Held is { Index: < 0 } other ? a with { Held = new(false, -1) { Either = (c, then, other) } }
                : throw new Unsupported("addresses of different spans meet");
        if (a.Width != b.Width)
            throw new Unsupported("values of different widths meet");
        string expr = $"(ite {c.Smt} {a.Smt} {b.Smt})";
        if (a.Number == NumberKind.Decimal) return DecimalValue(expr);
        var result = Name(expr, a.Width) with { Number = a.Number, View = SymbolicRules.JoinViews(a.View, b.View) };
        if (a.Number == NumberKind.Float) JoinFloat(result, c, a, b);
        if (BoundWideProducts && a.Width == 64 && b.Width == 64)
        {
            var left = Adjustment(a);
            var right = Adjustment(b);
            if (left.Base == right.Base)
                _adjustments[result.Smt] = (left.Base, Math.Max(left.Terms, right.Terms));
        }
        if (a.Width is 32 or 64 && a.K != null && b.K != null)
            _constantChoices[result.Smt] = (c.Smt, a.Smt, b.Smt);
        return result;
    }

    public Cond NonZero(Val v)
        => v.IsNullLiteral ? Cond.False
        : v.IsAsyncMarker || v.Workflow != null || v.Awaited != null || v.Sequence != null || v.Copy != null ? Cond.True
        : v.Clo != null || v.Row != null || v.GridRow != null || v.Strings != null || v.List != null || v.Table != null || v.Choice != null || v.Some != null || v.Items != null || v.Span is not null || v.Ref is not null || v.Obj is not null || v.Smt == "mixed" ? Not(NullOf(v))  // brtrue on a reference: not null
        : v.Bool ?? (v.K is ulong k ? (k != 0 ? Cond.True : Cond.False) : Name($"(not (= {v.Smt} (_ bv0 {v.Width})))"));

    public Val FromCond(Cond c)
        => c.K is bool k ? Const(k ? 1UL : 0, 32) with { Bool = c } : Name($"(ite {c.Smt} (_ bv1 32) (_ bv0 32))", 32) with { Bool = c };

    public Val Resize(Val v, int w, bool signed)
    {
        if (v.Width == w)
            return v;
        if (v.K is ulong k && SymbolicRules.CanResizeWord(v.Width, w))
            return Const(ConstantBits.ResizeWord(k, v.Width, w, signed), w);
        if (w < v.Width)
            return Name($"((_ extract {w - 1} 0) {v.Smt})", w);
        var result = Name($"((_ {(signed ? "sign" : "zero")}_extend {w - v.Width}) {v.Smt})", w);
        if (BoundWideProducts && signed && v.Width == 32 && w == 64) _signedWords.Add(result.Smt);
        TrackExtension(v, result, signed);
        return result;
    }

    // Keep only `bits` of v (sign- or zero-extended back): conv.i1, conv.u2 ...
    public Val Narrow(Val v, int bits, bool signed, int stackWidth)
    {
        return SymbolicRules.NarrowPlan(v.Width, bits, stackWidth) switch
        {
            Narrowing.Identity => v,
            Narrowing.Resize => Resize(v, stackWidth, signed),
            _ => Resize(Resize(v, bits, false), stackWidth, signed)
        };
    }

    // Keep a choice of literal rates as two constant multiplications.
    // The original condition selects the result, in the same bit width.
    readonly Dictionary<string, (string Test, string Yes, string No)> _constantChoices = new();

    public Val Binary(string op, Val a, Val b)
    {
        int w = a.Width;
        if (a.K is ulong x && b.K is ulong y)
        {
            ulong? r = op switch
            {
                "bvadd" or "bvsub" => WordOperations.AddOrSubtract(x, y, op == "bvsub"),
                "bvmul" => WordOperations.Product(x, y),
                "bvand" or "bvor" or "bvxor" => WordOperations.Bitwise(x, y, op),
                "bvudiv" or "bvurem" when y != 0 => WordOperations.UnsignedDivision(x, y, op == "bvurem"),
                "bvsdiv" or "bvsrem" when ConstantBits.CanFoldSignedDivision(x, y, w) =>
                    WordOperations.DivideWords(x, y, w, op == "bvsrem"),
                "bvshl" or "bvlshr" or "bvashr" => ConstantEvaluator.Shift(x, y, w, op),
                _ => null,
            };
            if (r is ulong k)
                return Const(k, w);
        }
        // A few identities keep constant-bounded loops constant.
        switch (ConstantBits.FoldZero(op, a.K == 0, b.K == 0))
        {
            case ZeroFold.Zero: return Const(0, w);
            case ZeroFold.Left: return a;
            case ZeroFold.Right: return b;
        }
        if (op == "bvmul" && a.K == null && b.K == null && _constantChoices.Count != 0)
        {
            if (_constantChoices.TryGetValue(a.Smt, out var left))
                return Name($"(ite {left.Test} (bvmul {left.Yes} {b.Smt}) (bvmul {left.No} {b.Smt}))", w);
            if (_constantChoices.TryGetValue(b.Smt, out var right))
                return Name($"(ite {right.Test} (bvmul {a.Smt} {right.Yes}) (bvmul {a.Smt} {right.No}))", w);
        }
        string body = $"({op} {a.Smt} {b.Smt})";
        // A power-of-two scale (especially an array stride) is a cheap shift.
        static bool Shift(Val v) => v.K is ulong k && System.Numerics.BitOperations.IsPow2(k);
        bool abstractable = op is "bvxor" or "bvadd" or "bvsub" || op == "bvmul" && !Shift(a) && !Shift(b);
        bool variable = a.K == null && b.K == null &&
            (op is "bvmul" or "bvsrem" or "bvurem" && w is 32 or 64 || op == "bvmul" && w == 128);
        var result = new Val(Define("t", $"(_ BitVec {w})", "()", body,
            abstractable ? new ProductTerm(op, w, a.Smt, b.Smt, a.K != null || b.K != null) : null,
            variable ? op : null, w), w, null);
        if (_words.Count != 0 && w is 32 or 64 && op is "bvadd" or "bvsub")
            _sums[result.Smt] = (a.Smt, b.Smt, op == "bvadd" ? 1 : -1);
        if (BoundWideProducts && w == 64 && op is "bvadd" or "bvsub" && _signedWords.Contains(b.Smt))
        {
            var delta = Adjustment(a);
            if (delta.Terms < 4) _adjustments[result.Smt] = (delta.Base, delta.Terms + 1);
        }
        if (w == 32 && b.K != null && op is "bvadd" or "bvsub" &&
            _accessIndices.Count <= MaxAccessIndices && _indexOffsets.Count < 256)
            _indexOffsets.TryAdd(result.Smt, body);
        if (w == 32 && op is "bvand" or "bvsub") Singles?.TrackMask(op, a, b, result);
        RelateDivision(op, a, b, result);
        RelateProduct(op, a, b, result);
        return result;
    }

    public Cond Compare(string op, Val a, Val b)
    {
        int w = a.Width;
        if (a.K is ulong x && b.K is ulong y)
        {
            if (ExecutionRules.ComparisonKind(op) == 0) throw new UnreachableException();
            return WordOperations.Compare(op, x, y, w) ? Cond.True : Cond.False;
        }
        if (RecordHead && a.K == null && b.K == null && op is "bvslt" or "bvsle" or "bvsgt" or "bvsge")
            return new(Define("c", "Bool", "()", $"({op} {a.Smt} {b.Smt})",
                new ProductTerm(op, w, a.Smt, b.Smt, false)), null);
        var test = Name($"({op} {a.Smt} {b.Smt})");
        if (w == 32 && Singles != null) test = Singles.Compare(op, a, b, test);
        if (op == "=" && (a.K is > 0 || b.K is > 0) && LiteralTests.Count < 8)
            LiteralTests.Add(test.Smt);
        return op == "=" && w is 32 or 64 && _words.Count != 0 ? FieldEquality(a, b, test) : test;
    }
}

// ---------------------------------------------------------------- execution

sealed class State
{
    public Caught? Caught;
    public FinallyExit? Cleanup;
    public ZeroFrame? Zero;
    public int Pc;
    public ProofPath? Trace;
    public required Cond Path;
    public Val[] Args = [];
    public Val[] Locals = [];
    public required List<Val> Stack;
    public ImmutableDictionary<int, string> Mem = ImmutableDictionary<int, string>.Empty;   // region -> its memory's current version
    public ImmutableDictionary<int, ArrayAllocation> FreshArrays = ImmutableDictionary<int, ArrayAllocation>.Empty;
    public List<ArrayUse>? LoopReads;
    // One of the paths a reference that is one of several objects split
    // into, before the instruction that needed it runs: not merged back.
    public bool Resolved;
    // The async interpreter follows paths separately. A new load of the
    // same symbolic id on one path must select the same region (or null).
    public ImmutableDictionary<string, int?>? ResolvedIds;
    // What the static constructor under proof stored in its own fields on
    // this path (null: paths that stored differently met).
    public ImmutableDictionary<string, Val>? CctorStores = ImmutableDictionary<string, Val>.Empty;

    public State Fork(int pc, Cond path) => new()
    {
        Pc = pc, Path = path, Args = (Val[])Args.Clone(), Locals = (Val[])Locals.Clone(), Stack = new(Stack), Mem = Mem,
        FreshArrays = FreshArrays, Caught = Caught, Cleanup = Cleanup, Zero = Zero,
        ResolvedIds = ResolvedIds, LoopReads = LoopReads,
        CctorStores = CctorStores, Trace = Trace,
    };
}

// One run of a method: its IL, how its arguments and locals are kept, the
// region of each whose address is taken (-1 for none) and its generic
// method's type arguments.
sealed class Frame
{
    public ImmutableArray<ExceptionRegion> Regions;
    public List<Proof.ItemLoop> ItemLoops = [];
    public bool CatchResults;
    public int PredicateDepth;
    public required MethodRef Method;
    public BlobReader Il;
    public Slot[] ArgSlots = [], LocalSlots = [];
    public int[] ArgRegion = [], LocalRegion = [];
    public string[] TypeArgs = [];
    // A method with contracts: how this run treats them (null for one
    // without). A pass at a call site, or the one after a return, runs
    // only the contract block, up to BlockEnd.
    public Pass? Pass;
    // Only a predicate directly inside an Ensures (including nested quantifiers).
    public ImmutableDictionary<int, string>? LambdaEntry;
    public HashSet<int>? OldSites;
    public int BlockEnd;
    public bool TrackPoints;
    public bool TracksAt(int pc) => TrackPoints && pc >= PreconditionsEnd;
    public Dictionary<int, int>? Points;
    public bool Root;
    public int PreconditionsEnd;
    public int ExecutableGuardsEnd;
    public BodyChecks Checks;
    public IntegerView ReturnView;
    public bool NoAlloc => (Checks & BodyChecks.NoAlloc) != 0;
    public bool TypedThrows => (Checks & BodyChecks.TypedThrows) != 0;
    public bool NoThrow => (Checks & BodyChecks.NoThrow) != 0;
    public bool NoOverflow => (Checks & BodyChecks.NoOverflow) != 0;
    public ProofCaller? Caller;
    public BodyChecks ChecksAt(int pc) =>
        pc < ExecutableGuardsEnd ? Checks : ProofRules.ChecksAt(Checks, pc, PreconditionsEnd);
}

// The contract block runs before a method's body (Requires hold, OldValue
// keeps its values) and again after it returns (Ensures hold of the memory
// it leaves, OldValue gives the kept values). At a call site (CallSite set)
// both passes stand for the body, which doesn't run: the caller must meet
// Requires and learns Ensures. In the method's own proof the body runs
// between them: Requires are assumed and Ensures must hold (Where).
sealed class Pass
{
    public bool After;
    public string? CallSite;
    public required string Where;
    public MethodRef Caller => CallSiteMethod ?? throw new Unsupported("missing caller for " + Where);
    public MethodRef? CallSiteMethod;  // where CallSite is, for its source line
    public int CallSitePc;
    // A run of a [ContractInvariantMethod]: "" assumes its Contract.Invariant
    // calls, any other text checks them and is what a failure says.
    public string? Invariant;
    public Cond MeasuredWhen = Cond.False;
    public Val? Result;  // Contract.Result<T>(): the value returned
    public ImmutableDictionary<int, string> Entry = ImmutableDictionary<int, string>.Empty;
    public WriteFrame? Writes;
    public readonly Dictionary<int, Val> Old = new();
    public bool CheckInlineRequires;
    public bool ModelTransition;
    public Action<State, string>? ModelFault;
    public string? Interface;
    public bool BlockOnly => Interface != null || CallSite is not null || After;
}

sealed record Return(Cond Path, Val? Value, ImmutableDictionary<int, string> Mem, ProofPath? Trace = null)
{
    public ZeroFrame? Zero { get; init; }
    public int ReturnPc { get; init; } = -1;
    public Val RequireValue() => Value ?? throw new Unsupported("missing return value");
}

// At: the method and IL offset the problem is at (-1: the method as a
// whole), for its source line.
sealed record Obligation(Cond Path, Cond Prop, string What, string Where, MethodRef AtMethod, int AtPc, string? StopsScan = null, ProofCaller? Caller = null, ProofPath? Trace = null, Requirement? Requirement = null, bool BlocksComparison = true, string? PredicateIndex = null, bool NullThrow = false, string? RuntimeException = null, (string Name, Slot Slot)[]? SetupArguments = null);

sealed partial class Proof
{
    const int Limit = 160;
    const int MaxDepth = 40;
    World world;
    readonly int nativeWidth;
    readonly Smt _s;

    public Proof(World world, int nativeWidth)
    {
        this.world = world;
        this.nativeWidth = nativeWidth;
        _s = new Smt
        {
            ObjectId = ObjectId,
            StringId = StringIdOf,
            StringOf = StringOf,
            JoinStringText = JoinStringText,
            JoinCollections = JoinCollections,
            ObjectRegions = ObjectRegions,
            ArrayRefOf = ArrayRefOf
        };
        if (!SaturatingCasts) _s.Singles = new(_s);
    }

    readonly List<Obligation> _obligations = new();
    readonly List<(string Name, Slot Slot, int Bits)> _inputs = new();
    readonly Stack<string> _calls = new();
    readonly List<Region> _regions = new();
    sealed record SpanInput(string Name, int ElemBytes, string Mem, string? Start, string? Element);
    readonly List<SpanInput> _spanInputs = new();
    readonly List<(string Name, Layout Layout)> _objectInputs = new();
    readonly List<(string Name, string Id)> _choiceInputs = new();
    readonly List<string> _stringInputs = new();

    // Metadata probes have no method under proof and never invoke the solver.
    (MethodRef Method, Solver Solver)? _execution;
    MethodRef _self => _execution?.Method ?? throw new InvalidOperationException("No method under proof.");
    Module _code => _self.M;
    Solver _solver => _execution?.Solver ?? throw new InvalidOperationException("No active solver.");

    static List<string> ParameterNames(Module m, MethodDefinition md) =>
        md.GetParameters().Select(p => m.R.GetParameter(p)).Where(p => p.SequenceNumber > 0)
            .OrderBy(p => p.SequenceNumber).Select(p => m.R.GetString(p.Name)).ToList();

    Val ScalarInput(string name, Slot slot, bool utcClock = false)
    {
        Val v;
        if (slot.Type == "Boolean")
        {
            // A bool is 0 or 1, at the stack's 32 bits.
            v = _s.Fresh(name, 32);
            _inputs.Add((name, slot, 32));
            _s.Defs.Append($"(assert (bvule {v.Smt} (_ bv1 32)))\n");
        }
        else
        {
            v = _s.Resize(FreshScalar(name, slot, utcClock), slot.StackWidth, slot.Signed);
            if (v.OffsetTicks is { K: null } offset) _inputOffsets.Add(name, offset);
            _inputs.Add((name, slot, slot.Bits));
            if (slot.Type is not null && !FrameworkTime(slot.Type))
                InputIds(v.Smt, slot.Type, 0);
        }
        return v;
    }

    public bool CheckingDeterministicContract { get; private set; }

    public void RunSpec(Module m, MethodDefinitionHandle h, Solver solver, bool infer = false, Trial trial = Trial.None,
        string? derived = null, bool skipDeterminism = false, CallerCheck? caller = null)
    {
        var md = m.R.GetMethodDefinition(h);
        bool instance = !md.Attributes.HasFlag(MethodAttributes.Static);
        HashSet<string> structs = [];
        var sig = md.DecodeSignature(new TypeText(m, structs: structs), null);
        string where = m.TypeName(md.GetDeclaringType()) + "::" + m.R.GetString(md.Name);
        var self = world.Resolve(m, h).RequireDefinition();
        _execution = (self, solver);
        world = world.ForSpec(self);
        _callerOnly = caller?.CallerOnly == true;
        ReadOpaqueTargets();
        CheckTrustedContract(self);
        bool reach = m.HasAttribute(h, "ReachableAttribute");
        var aggregate = m.FindAttribute(h, "AggregateAttribute");
        if (reach && (m.HasAttribute(h, "StateMachineAttribute") || m.HasAttribute(h, "ConcurrentProveAttribute") ||
            m.HasAttribute(h, "ProveFailsAttribute")))
            throw new Unsupported("check [Reachable] separately from other proof markers");
        if (m.HasAttribute(h, "InvariantAttribute") &&
            (!reach && aggregate == null && !m.HasAttribute(h, "StateMachineAttribute") || m.HasAttribute(h, "ConcurrentProveAttribute")))
            throw new Unsupported("[Invariant] requires a [StateMachine], [Aggregate] or [Reachable] spec");
        if (trial == Trial.Throws) _throwPaths = new(StringComparer.Ordinal);
        if (ReadExceptionContract(self)) infer = false;
        world.Implementations.TryGetValue(self, out var implementations);
        var interfaces = implementations?.GetValueOrDefault(derived ?? DeclaringType(self));
        bool ownership = m.HasOwnership(h) || world.ReceiverChecks.Contains(self);
        if (ownership && (aggregate != null || reach || m.HasAttribute(h, "ConcurrentProveAttribute") || m.HasAttribute(h, "StateMachineAttribute")))
            throw new Unsupported("check ownership separately from concurrency and state machines");
        if (aggregate is { } pair)
        {
            PrepareAggregate(pair, sig);
            return;
        }
        if (m.HasAttribute(h, "ConcurrentProveAttribute"))
        {
            PrepareConcurrent(sig);
            return;
        }
        if (Explain && Primitive(sig.ReturnType) is "Int32" or "UInt32" or "Int64" or "UInt64" or "IntPtr" or "UIntPtr" or "Boolean")
            _returnType = SlotOf(sig.ReturnType);
        if (md.RelativeVirtualAddress == 0 && world.ReceiverSlots.GetValueOrDefault(self)?.Declared == true &&
            md.Attributes.HasFlag(MethodAttributes.Abstract))
        {
            // This proves the receiver obligation only. There is no body
            // here on which to check any independent method promises.
            if (trial != Trial.None || TypedThrows || m.RequiresPurity(h) ||
                new[] { "Prove", "ProveFails", "NoThrow", "NoEscape", "NoOverflow", "Deterministic",
                    "NoAlloc", "EquivalentTo", "DecisionTable", "AssumeContract", "ContractModel", "StatefulModel", "CheckOwnership" }
                    .Any(name => m.HasAttribute(h, name + "Attribute")))
                throw new Unsupported("additional proof obligations on an abstract [BorrowedReceiver] method");
            OwnershipOf(self);
            CheckObjectScopes(self, md, requireScope: false);
            return;
        }
        if (md.RelativeVirtualAddress == 0) throw new Unsupported("no IL body: " + self.Key);
        if (m.FindAttribute(h, reach ? "ReachableAttribute" : "StateMachineAttribute") is { } machine)
        {
            if (reach && sig.ParameterTypes.Length != 1) throw new Unsupported("[Reachable] needs a state predicate");
            PrepareMachine(machine, sig, reach);
            return;
        }
        if (m.HasAttribute(h, "DecisionTableAttribute"))
            StartDecisionTable(self, sig);
        // A static constructor proved as a spec: its type's statics are
        // what it sets, not modelled before it runs.
        if (m.R.GetString(md.Name) == ".cctor")
        {
            (_cctorOf, _cctorModule) = (md.GetDeclaringType(), m);
            // Field initializers run straight through: a read of one of its
            // fields then gives what it stored on the way.
            _cctorStraight = BranchTargets(m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader()).Count == 0;
        }
        // A closure's body proved on its own (it makes a checked object)
        // would take what it captured as anything: the code that made it
        // knew more. It is reported, with the way out.
        bool makes = MakesCheckedObject(self);
        if (makes && (FunctionBody(self) || LocalFunction(self)) && Captures(self) && !Contracts(self).Has)
            throw new Unsupported("a closure that makes a checked object from what it captured (call a factory with a contract instead)");
        // An iterator's or async method's body: its fields are the method's
        // locals and arguments, which the method that made it knew.
        if (makes && StateMachine(self))
            throw new Unsupported("an iterator or async method that makes a checked object (call a factory with a contract instead)");
        bool inheritedWriter = derived != null && InvariantOf(derived) != null && MayChangeReceiver(self);
        bool contracted = Contracts(self).Has || KeepsPrivately(self) || inheritedWriter;
        ReadContractModels(self);
        PrepareCallChecks(self);
        var captures = CapturedWriters(self, out bool indirect);
        if (captures.Count > 0 && StateMachine(self))
            throw new Unsupported($"a state machine that may change captured {string.Join(", ", captures)} with an invariant");
        // A lambda compiled directly onto its receiver already has the
        // normal receiver obligation. Only its consumers need a new edge.
        if (!indirect && captures.Count == 1 && captures.Contains(DeclaringType(self)) && PreservedInvariant(self) != null)
            captures.Clear();
        if (captures.Count > 0 && (indirect || captures.Count != 1 || !ClosureModelled(DeclaringType(self)) || contracted))
            throw new Unsupported("a complex closure that may change an object with an invariant");
        string? captured = captures.SingleOrDefault();
        bool noThrow = trial == Trial.NoThrow || m.HasAttribute(h, "NoThrowAttribute");
        bool lifetime = trial == Trial.NoEscape || m.HasAttribute(h, "NoEscapeAttribute");
        if (lifetime || ownership)
            CheckObjectScopes(self, md, requireScope: lifetime);
        // A subclass's interface does not constrain arbitrary base instances.
        // As for a lifetime check, retain all independent proof obligations.
        bool subclassOnly = implementations != null && interfaces == null && derived == null;
        if (caller == null && (lifetime || ownership || subclassOnly) && !noThrow && !TypedThrows && _rules == null && !infer && !m.HasAttribute(h, "EquivalentToAttribute")
            && !m.HasAttribute(h, "DeterministicAttribute") && !m.HasAttribute(h, "NoOverflowAttribute")
            && !contracted && !makes && captures.Count == 0 && !ChecksInitialization(self)
            && interfaces == null && !ChecksArguments(self) && !m.RequiresPurity(h) && !m.HasAttribute(h, "NoAllocAttribute")
            && !m.HasAttribute(h, "ProveAttribute") && (subclassOnly || !m.HasAttribute(h, "ProveFailsAttribute")))
            return;
        // Recursive reference arrays have no flat record layout. Check the
        // implicit non-null initialization obligation directly on the two
        // constructors. Leave all other contracts to the regular interpreter.
        if (instance && IsCtor(self) && sig.ParameterTypes.IsEmpty && trial == Trial.None && !infer &&
            derived == null && !contracted && !makes && captures.Count == 0 && implementations == null &&
            !TypedThrows && _rules == null && !m.RequiresPurity(h) && md.GetCustomAttributes().Count == 0 &&
            ChecksInitialization(self) && InitializedTreeRoot(self))
            return;
        if (m.Attribute(h, "EquivalentToAttribute", out string? reference))
            _equivalentTo = ResolveReference(self, reference, sig);
        bool wantsDeterminism = m.HasAttribute(h, "DeterministicAttribute");
        _deterministic = wantsDeterminism && !skipDeterminism;
        CheckingDeterministicContract = _deterministic && Contracts(self).Has;
        if (_deterministic) CheckComparisonSignature(self, sig, Comparison.Deterministic);
        // [ProveFails] alone denotes a negative spec. With [NoThrow] a
        // false return is legal unless [Prove] also checks the result.
        bool marked = _rules != null || m.HasAttribute(h, "ProveAttribute") ||
            !noThrow && !TypedThrows && !wantsDeterminism && _equivalentTo == null && m.HasAttribute(h, "ProveFailsAttribute");
        // Returning a cold workflow only constructs it. Its assertions have
        // no coverage until the caller explicitly runs the computation.
        if (marked && OpenName(sig.ReturnType) == AsyncType)
            throw new Unsupported("returning F# Async does not run it. Use Async.RunSynchronously in a Boolean spec");
        // A spec of another type is checked only for what fails on the way.
        bool managedTask = (marked || caller?.Task == true) && AnyTaskResult(sig.ReturnType) != null && !UsesZeroCore() && world.ZeroDotnetDirectory == null;
        bool taskSpec = managedTask || marked && TaskResult(sig.ReturnType) == "Boolean";
        bool returnsBool = (sig.ReturnType == "Boolean" || taskSpec && TaskResult(sig.ReturnType) == "Boolean") && marked && (implementations == null || m.HasAttribute(h, "ProveAttribute"));
        _statesDomain = returnsBool;
        if (!_tracksEffects && returnsBool && !instance && sig.ReturnType == "Boolean" &&
            trial == Trial.None && !infer && !contracted && !makes && !lifetime && !ownership &&
            captures.Count == 0 && implementations == null && !TypedThrows && _rules == null &&
            !_deterministic && _equivalentTo == null && _mutation == null && !_compareMutation &&
            !m.RequiresPurity(h) && !m.HasAttribute(h, "NoAllocAttribute") &&
            (sig.ParameterTypes.IsEmpty && TryFiniteSpec(self) ||
             sig.ParameterTypes is [Pairs, "Double[]", Pairs] && TryWeightedSpec(self)))
            return;
        bool integerGridInput = sig.ParameterTypes is ["Int32[][]", ..] && sig.ParameterTypes.Skip(1).All(t => t == "Int32");
        bool listSpec = m.IsFSharp && sig.ParameterTypes.Any(IsFSharpList) &&
            sig.ParameterTypes.All(t => t == "Int32" || IsFSharpList(t));
        bool arraySpec = !m.IsFSharp && sig.ParameterTypes.All(t => t is "Int32[]" or "Int32");
        // A square-grid replay fixes the side and executes the original IL.
        // It needs no language-specific model of F# array loops.
        _canUnrollArrays = !contracted && (arraySpec || listSpec || integerGridInput);
        if (instance || !returnsBool || taskSpec || _rules != null || _deterministic ||
            _equivalentTo != null || m.IsFSharp && !_canUnrollArrays)
            ShortInputRun = null;
        if (!instance && returnsBool && sig.ParameterTypes is [var nodeType, ..] &&
            (sig.ParameterTypes.Length == 1 || sig.ParameterTypes is ["Char[][]", "Int32[]"] or ["Int32", "Int32[][]"] || sig.ParameterTypes.Length == 2 &&
                (sig.ParameterTypes[1] == nodeType || sig.ParameterTypes[1] == "Int32") ||
                sig.ParameterTypes is [_, var secondNode, var childType] && childType == nodeType &&
                    (secondNode == "Int32" || secondNode == nodeType) ||
                sig.ParameterTypes is [_, "Int32", var otherParent, "Int32"] && otherParent == nodeType) &&
            TryNodeSpec(self, nodeType, sig.ParameterTypes.Length >= 2 ? sig.ParameterTypes[1] : null,
                sig.ParameterTypes.Length,
                trial == Trial.None && !infer && !contracted && !makes &&
                captures.Count == 0 && implementations == null && !TypedThrows && _rules == null &&
                !_deterministic && _equivalentTo == null && _mutation == null && !_compareMutation &&
                !m.RequiresPurity(h) && !m.HasAttribute(h, "NoAllocAttribute")))
            return;
        var names = md.GetParameters().Select(p => m.R.GetParameter(p)).Where(p => p.SequenceNumber > 0)
            .OrderBy(p => p.SequenceNumber).Select(p => m.R.GetString(p.Name)).ToList();
        // An instance method's object (or struct) is an input too: `this`,
        // any fields, never null.
        string owner = captured ?? derived ?? m.TypeName(md.GetDeclaringType());
        if (instance)
            names.Insert(0, "this");
        var args = new Val[sig.ParameterTypes.Length + (instance ? 1 : 0)];
        var mem = ImmutableDictionary<int, string>.Empty;
        if (!instance && marked && sig.ParameterTypes is ["Char[][]"] && sig.ReturnType == "Boolean")
            PrepareGrid(self);
        if (!instance && marked && integerGridInput && sig.ReturnType == "Boolean")
            PrepareIntegerGrid(self);
        var slots = new Slot[args.Length];
        var inNames = new string[args.Length];
        for (int i = 0; i < args.Length; i++)
        {
            if (sig.GenericParameterCount > 0 && m.IsFSharp && i < names.Count && (!instance || i > 0) &&
                sig.ParameterTypes[i - (instance ? 1 : 0)].StartsWith("!!", StringComparison.Ordinal))
                throw new Unsupported($"generic parameter {names[i]} in {where}. Add a concrete type annotation or call it from a specialized spec");
            slots[i] = instance && i == 0 ? new Slot(0, 0, false, 'r') { Type = owner }
                : IsCtor(self) ? ConstructorSlot(self, sig.ParameterTypes[i - 1])
                : CollectionSlot(sig.ParameterTypes[i - (instance ? 1 : 0)], captured != null);
            // In SMT the inputs are in_<name>: a spec's parameter could be called
            // t0 (a name made here) or "and".
            // A string array also declares _len and _null. Keep both
            // separate from user parameters such as a_len and a_null.
            inNames[i] = (slots[i].Kind == 'Q' ? "sq_" : "in_") + SmtName(i < names.Count ? names[i] : "a" + i);
        }
        // Inputs that a caller could make one: the same object twice, one
        // array twice, spans over the same memory. This run proves one way
        // they can coincide (AliasCase); the driver runs every way.
        if (m.IsFSharp && !instance && marked && _rules == null)
            ListRecordParameters(slots);
        int[] block = AliasBlocks(m, h, self, slots);
        _parameters = (inNames, slots, block);
        var blockRegion = new Dictionary<int, (int Region, Val Size, Val? OwnerLen, Cond? OwnerNull)>();
        bool Shared(int i) => block[i] >= 0 && block.Count(b => b == block[i]) > 1;
        int First(int i) => Array.IndexOf(block, block[i]);
        bool RequiresRows(int i) => NonNullRows(self, i + (instance ? 0 : 1), sig.ParameterTypes[i - (instance ? 1 : 0)], []);
        // What the cases don't model yet: a span over an object's field, and
        // a struct (a struct method's `this`) inside another input.
        var objects = Enumerable.Range(0, args.Length).Where(k => slots[k].Kind == 'r' && slots[k].Type is not null).ToList();
        int spanOnly = Array.FindIndex(slots, sl => sl.Kind == 'S' && sl.Type != "array");
        if (instance && IsValueType(m, m.R.GetTypeDefinition(md.GetDeclaringType())) && !m.HasAttribute(h, "SeparateInputsAttribute"))
        {
            _structReceiver = owner;
            if (slots.Any(sl => sl.Type == "array" && (sl.Elem == owner || ArrayLayout(sl.Elem) is { } row && Holds(row, owner))))
                throw new Unsupported("the struct receiver may be an element of an array argument");
        }
        // (A span may be over an array a field holds too: ArrayFrom refuses.)
        _spansOverArrays = spanOnly >= 0 && !m.HasAttribute(h, "SeparateInputsAttribute") && WritesMemory(self);
        if (spanOnly >= 0 && objects.Count > 0 && !m.HasAttribute(h, "SeparateInputsAttribute") && WritesMemory(self))
            throw new Unsupported($"span {InputName(inNames[spanOnly])} may be over a field of {InputName(inNames[objects[0]])}: mark the spec [SeparateInputs] if what it calls requires it isn't");
        foreach (int x in objects)
            foreach (int y in objects)
                if (x < y && (block[x] < 0 || block[x] != block[y])
                    && (Holds(LayoutOf(slots[x].RequireType()), slots[y].RequireType()) || Holds(LayoutOf(slots[y].RequireType()), slots[x].RequireType())))
                    throw new Unsupported($"input {InputName(inNames[x])} or {InputName(inNames[y])} may be a struct inside the other");
        foreach (var shared in _shared.Values) SharedRegion(shared);
        for (int i = 0; i < args.Length; i++)
        {
            Slot slot = slots[i];
            string name = inNames[i];
            if (slot.Kind == 'G')
            {
                args[i] = _integerGrid?.Input ?? _grid!.Input;
                continue;
            }
            if (slot.Kind == 'R')
            {
                string type = slot.RequireType(), field = "fs_" + name[3..];
                var at = ListElement(type, field, DeclaredNonNull(self, i + 1, type));
                _listInputs[field] = (new ListV(OneIndex, at), type);
                _singleRows.Add(field);
                args[i] = at(ZeroIndex);
                continue;
            }
            if (slot.Kind == 'Q')
            {
                if (slot.Type == StringList)
                {
                    if (Shared(i) && First(i) != i)
                    {
                        args[i] = args[First(i)];
                        _aliases.Add($"{InputName(name)} is {InputName(inNames[First(i)])}");
                        continue;
                    }
                    bool required = Enumerable.Range(0, args.Length).Any(k =>
                        (k == i || Shared(i) && block[k] == block[i]) &&
                        DeclaredNonNull(self, k + (instance ? 0 : 1), StringList));
                    int region = _regions.Count;
                    _regions.Add(new(name, Smt.Const(4 + StringIdBytes * MaxArrayLength, 64),
                        Logical: true, PreExisting: true));
                    mem = mem.SetItem(region, _s.FreshMem(name + "_mem"));
                    args[i] = new Val("strings", 0, null, Null: required ? null : NullInput(name))
                        { Strings = new(region, null) };
                    continue;
                }
                int seq = i + (instance ? 0 : 1);
                args[i] = UnknownStringArray(name, DeclaredNonNull(self, seq, slot.RequireType()) ? null : NullInput(name));
                _inputStringArrays.Add(args[i].Strings!);
                _inputs.Add((args[i].Strings!.Length!.Smt, ScalarSlot("Int32"), 32));
                continue;
            }
            if (slot.Kind == 'k')
            {
                args[i] = UnknownToken;
                continue;
            }
            if (slot.Kind == 'u')
            {
                args[i] = NullLiteral;
                continue;
            }
            if (slot.Kind is 'p' or 'V' && CaseParameter(self, i + (instance ? 0 : 1), slot) is { } packed)
            {
                // Resolve references after all direct arguments exist. A payload
                // may alias an argument that appears later in the signature.
                if (_spansOverArrays) throw new Unsupported("a span may alias a field of a union payload");
                slots[i] = packed;
                continue;
            }
            if (slot.Kind == 'J') continue; // record payloads can alias later arguments
            if (slot.Kind is 'l' or 'p' or 'V')
            {
                int seq = i + (instance ? 0 : 1);
                if (IsImmutableSequence(slot.Type))
                {
                    bool present = DeclaredNonNull(self, seq, slot.RequireType());
                    args[i] = AnySequence(slot.RequireType(), name, present ? null : NullInput(name),
                        m.Nullness(h, seq, argument: 1) == 1, input: true);
                    continue;
                }
                if (slot.Kind == 'l')
                    slot = ListSlot(slot, m, m.Nullness(self.H, seq, argument: 1));
                args[i] = FunctionalInput(slot, name, DeclaredNonNull(self, seq, slot.RequireType()),
                    slot.Kind == 'l' && m.IsFSharp && m.Nullness(h, seq, argument: 1) != 2);
                continue;
            }
            if (slot.Kind == 'D')
            {
                int seq = i + (instance ? 0 : 1);
                string tableType = slot.RequireType();
                if (QueueOrStack(tableType) && FunctionalTypes(tableType) is [TextReferencePair or TextValuePair])
                    throw new Unsupported("a stack input with unknown contents");
                if (tableType == StringRows) throw new Unsupported("a list of unknown string rows");
                if (QueueModel.ForType(tableType) is { } queueModel)
                    throw new Unsupported($"a {queueModel.Name} input with unknown contents");
                string declared = sig.ParameterTypes[i - (instance ? 1 : 0)];
                if ((MutableTable(tableType) || IsImmutableTable(tableType)) && StandardTableOf(declared) == null && !md.GetParameters().Select(m.R.GetParameter)
                    .Any(p => p.SequenceNumber == seq && m.Has(p.GetCustomAttributes(), "DefaultComparerAttribute")))
                    throw new Unsupported($"a{(MutableTable(tableType) ? " mutable" : "n immutable")} collection input needs [DefaultComparer]");
                if (Shared(i) && First(i) != i)
                {
                    args[i] = args[First(i)];
                    _aliases.Add($"{InputName(name)} is {InputName(inNames[First(i)])}");
                    continue;
                }
                bool required = DeclaredNonNull(self, seq, tableType) || Shared(i) &&
                    Enumerable.Range(0, args.Length).Any(j => block[i] == block[j] && DeclaredNonNull(self, j + (instance ? 0 : 1), tableType));
                bool requiredValue = m.IsFSharp &&
                    RequiredMapValue(tableType, structs, index => m.Nullness(h, seq, index)) || Enumerable.Range(instance ? 1 : 0, sig.ParameterTypes.Length)
                        .Any(k => (k == i || Shared(i) && block[k] == block[i]) && RequiredValue(self, k + (instance ? 0 : 1), sig.ParameterTypes[k - (instance ? 1 : 0)]));
                args[i] = InputTable(tableType, name, required ? null : NullInput(name), ref mem, requiredValue);
                continue;
            }
            if (slot.Kind == 'S' && FrameworkRune(slot.Elem)) _runeInputs.Add(name);
            if (slot.Kind == 'S' && Shared(i))
            {
                // Spans and arrays in one memory: an array of the block owns
                // it (from 0, its length); a span is any part of it. With no
                // array, the memory is of any size.
                int b = block[i];
                int ownerIndex = Enumerable.Range(0, args.Length).FirstOrDefault(k => block[k] == b && slots[k].Type == "array", -1);
                if (!blockRegion.TryGetValue(b, out var shared))
                {
                    string first = inNames[First(i)];
                    Val? size, ownerLen = null;
                    Cond? ownerNull = null;
                    if (ownerIndex >= 0)
                    {
                        string on = inNames[ownerIndex];
                        ownerLen = _s.Fresh(on + "_len", 32);
                        BoundArrayLength(ownerLen, ArrayStorageBytes(slots[ownerIndex]) ?? 1);
                        size = _s.Binary("bvmul", _s.Resize(ownerLen, 64, false), Smt.Const((ulong)slots[ownerIndex].ElemBytes, 64));
                        // The arrays of a block are one array here: non-null
                        // if any of them is declared so.
                        bool anyNonNull = Enumerable.Range(0, args.Length).Any(k => block[k] == b && slots[k].Type == "array"
                            && DeclaredNonNull(self, k - (instance ? 1 : 0) + 1, "array"));
                        ownerNull = anyNonNull ? null : NullInput(on);
                    }
                    else
                        size = _s.Fresh(first + "_size", 64);
                    if (nativeWidth < 64 && (ownerIndex < 0 || !LogicalArray(slots[ownerIndex].Elem)))
                        _s.Defs.Append($"(assert (bvult {size.Smt} (_ bv{1UL << nativeWidth} 64)))\n");
                    // Decimal storage has a logical encoding. Two aliases of
                    // one decimal array are fine, a byte view is not.
                    bool decimals = Enumerable.Range(0, slots.Length).Any(k => block[k] == b && slots[k].Elem == "Decimal");
                    if (decimals && Enumerable.Range(0, slots.Length).Any(k => block[k] == b && slots[k].Type != "array"))
                        throw new Unsupported("decimal storage shared with another span");
                    bool rows = ownerIndex >= 0 && LogicalArray(slots[ownerIndex].Elem);
                    if (rows && Enumerable.Range(0, slots.Length).Any(k => block[k] == b && slots[k].Type != "array"))
                        throw new Unsupported("record array storage shared with a span");
                    // (An array's: one a field may hold too.)
                    _regions.Add(ownerIndex >= 0
                        ? new(first, size, Logical: decimals || rows, PreExisting: true, ArrayOf: ArrayElem(slots[ownerIndex].Elem), ArrayLen: ownerLen, ElemBytes: slots[ownerIndex].ElemBytes)
                        : new(first, size, Logical: decimals));
                    // One non-null element contract constrains the common input.
                    string input = _s.FreshMem(first + "_mem");
                    if (rows) input = InputRowMemory(input, slots[ownerIndex]);
                    if (rows && Enumerable.Range(0, args.Length).Any(k => block[k] == b && RequiresRows(k)))
                        input = NonNullRowMemory(input, slots[ownerIndex]);
                    mem = mem.SetItem(_regions.Count - 1, input);
                    blockRegion[b] = shared = (_regions.Count - 1, size, ownerLen, ownerNull);
                    if (ownerIndex >= 0)
                    {
                        _inputArrays.Add(shared.Region);
                        _spanInputs.Add(new(inNames[ownerIndex], slots[ownerIndex].ElemBytes, input, null, slots[ownerIndex].Elem));
                        if (SharedOf(slots[ownerIndex].Elem) is { } sharedRows)
                            ShowSharedElements(sharedRows, inNames[ownerIndex], shared.Region, input);
                    }
                }
                if (slot.Type == "array")
                {
                    // One array: the same length, the same null.
                    if (i != ownerIndex)
                        _aliases.Add($"{InputName(name)} is {InputName(inNames[ownerIndex])}");
                    args[i] = new("array", 0, null, Span: new(shared.Region, Smt.Const(0, 64), shared.OwnerLen ?? throw new Unsupported("missing shared array length"), slot.ElemBytes), Null: shared.OwnerNull);
                    continue;
                }
                Val start = _s.Fresh(name + "_start", 64), len = _s.Fresh(name + "_len", 32);
                _s.Defs.Append($"(assert (bvsge {len.Smt} (_ bv0 32)))\n");
                Val bytes = _s.Binary("bvmul", _s.Resize(len, 64, false), Smt.Const((ulong)slot.ElemBytes, 64));
                _s.Defs.Append($"(assert (and (bvule {start.Smt} {shared.Size.Smt}) (bvule {bytes.Smt} (bvsub {shared.Size.Smt} {start.Smt}))))\n");
                _spanInputs.Add(new(name, slot.ElemBytes, inNames[First(i)] + "_mem", start.Smt, slot.Elem));
                if (First(i) != i)
                    _aliases.Add($"{InputName(name)} shares memory with {InputName(inNames[First(i)])}");
                args[i] = new("span", 0, null, Span: new(shared.Region, start, len, slot.ElemBytes));
                continue;
            }
            if (slot.Kind == 'S')
            {
                // Any length, any contents; an array may be null.
                Val len = _s.Fresh(name + "_len", 32);
                if (slot.Type == "array") BoundArrayLength(len, ArrayStorageBytes(slot) ?? 1);
                else _s.Defs.Append($"(assert (bvsge {len.Smt} (_ bv0 32)))\n");
                Val size = _s.Binary("bvmul", _s.Resize(len, 64, false), Smt.Const((ulong)slot.ElemBytes, 64));
                // On a 32-bit target a span (over native memory too) fits in
                // the address space: a bigger one would have two indexes at
                // one address, which can't happen.
                if (nativeWidth < 64 && !LogicalArray(slot.Elem))
                    _s.Defs.Append($"(assert (bvult {size.Smt} (_ bv{1UL << nativeWidth} 64)))\n");
                // (An array: one a field may hold too.)
                bool ofDecimals = slot.Elem == "Decimal";
                _regions.Add(slot.Type == "array" ? new(name, size, Logical: ofDecimals || LogicalArray(slot.Elem), PreExisting: true, ArrayOf: ArrayElem(slot.Elem), ArrayLen: len, ElemBytes: slot.ElemBytes) : new(name, size, Logical: ofDecimals));
                if (slot.Type == "array")
                    _inputArrays.Add(_regions.Count - 1);
                string input = _s.FreshMem(name + "_mem");
                if (slot.Type == "array") input = InputRowMemory(input, slot);
                if (slot.Type == "array" && RequiresRows(i))
                    input = NonNullRowMemory(input, slot);
                mem = mem.SetItem(_regions.Count - 1, input);
                _spanInputs.Add(new(name, slot.ElemBytes, input, null, slot.Elem));
                if (slot.Type == "array" && SharedOf(slot.Elem) is { } sharedRows)
                    ShowSharedElements(sharedRows, name, _regions.Count - 1, input);
                args[i] = new(slot.Type == "array" ? "array" : "span", 0, null, Span: new(_regions.Count - 1, Smt.Const(0, 64), len, slot.ElemBytes),
                    Null: slot.Type == "array" && !DeclaredNonNull(self, i - (instance ? 1 : 0) + 1, "array") ? NullInput(name) : null);  // F# passes null arrays too
                continue;
            }
            if (slot.Kind == 'r' && slot.Type is not null)
            {
                if (_writerSample is { } sample)
                {
                    if (sample.Name == name)
                        args[i] = SampleWriter(sample.Ctor, ref mem);
                    else if (Shared(i) && inNames[First(i)] == sample.Name)
                    {
                        args[i] = args[First(i)];
                        _aliases.Add($"{InputName(name)} is {InputName(sample.Name)}");
                    }
                    else throw new Unsupported("unrelated writer input");
                    continue;
                }
                // An object: any fields, in memory of its own; null too, but
                // `this` and F# code's own types.
                bool mayBeNull = instance && i == 0 ? captured != null && CaptureMayBeNull(self, captured)
                    : !DeclaredNonNull(self, i - (instance ? 1 : 0) + 1, slot.Type);
                if (SharedOf(slot.Type) is { } sharedClass)
                {
                    args[i] = SharedInput(sharedClass, name, mayBeNull);
                    continue;
                }
                // Of a closed hierarchy with more than one type: one object
                // of each it can be, the input is one of them (or null).
                var concrete = instance && i == 0 && FSharpUnion(slot.Type) != slot.Type ? null : ConcreteTypes(slot.Type);
                // (One type whose objects are all singletons, an F# union
                // with cases without fields only, is a choice of them too.)
                if (concrete is not null && !(concrete.Count == 1 && concrete[0] == slot.Type && Singletons(slot.Type) is null))
                {
                    if (Shared(i))
                    {
                        // Two children of a recursive union may be the same
                        // case object. Share the symbolic choice as well.
                        if (Enumerable.Range(0, args.Length).Any(k => block[k] == block[i] && slots[k].Type != slot.Type))
                            throw new Unsupported($"input {InputName(name)}, of several types, that may be another input");
                        if (First(i) != i)
                        {
                            args[i] = args[First(i)];
                            _aliases.Add($"{InputName(name)} is {InputName(inNames[First(i)])}");
                            continue;
                        }
                        mayBeNull &= !Enumerable.Range(0, args.Length).Any(k => block[k] == block[i]
                            && DeclaredNonNull(self, k + (instance ? 0 : 1), slot.Type));
                    }
                    Val id = _s.Fresh(name, 32);
                    var cases = new List<int>();
                    foreach (string t in concrete)
                        if (Singletons(t) is { } singles)
                            cases.AddRange(singles);
                        else
                            cases.Add(MakeObject($"{InputName(name)} as {TypeShort(t)}", t, true));
                    string one = string.Join(" ", cases.Select(k => $"(= {id.Smt} {IdOf(k).Smt})"));
                    _s.Defs.Append($"(assert (or {(mayBeNull ? $"(= {id.Smt} (_ bv0 32)) " : "")}{one}))\n");
                    _choiceInputs.Add((name, id.Smt));
                    args[i] = new(id.Smt, 0, null, Null: mayBeNull ? _s.Compare("=", id, Smt.Const(0, 32)) : Cond.False, Obj: new(cases.ToArray(), Type: slot.Type));
                    continue;
                }
                Layout l = LayoutOf(slot.Type);
                bool exact = instance && i == 0 ? IsSealed(slot.Type) : concrete is [var only] && only == slot.Type;
                if (Shared(i) && First(i) != i)
                {
                    // One object with an input before it: its memory, laid
                    // out as the more derived of the two types; null only
                    // if both may be.
                    int j = First(i);
                    int region = args[j].Ref?.Mem ?? throw new Unsupported("missing shared object");
                    int at = _objectInputs.FindIndex(o => o.Name == inNames[j]);
                    // A later alias can pin down an override even if the
                    // subclass adds no fields to the base layout.
                    Layout previous = _objectInputs[at].Layout;
                    if (exact || l.Size > previous.Size || l.Size == previous.Size && l.Type != previous.Type
                        && IsA(l.Type, previous.Type, cases: false) == true)
                    {
                        _regions[region] = _regions[region] with { Size = Smt.Const((ulong)l.Size, 64), Fields = l, Exact = exact };
                        _objectInputs[at] = (inNames[j], l);
                    }
                    if (!mayBeNull)
                        for (int k = 0; k < i; k++)
                            if (block[k] == block[i])
                                args[k] = args[k] with { Null = null };
                    args[i] = args[j];
                    _aliases.Add($"{InputName(name)} is {InputName(inNames[j])}");
                    continue;
                }
                // FirstIds can append singleton regions for fields of this object.
                int inputRegion = _regions.Count;
                _regions.Add(new(name, Smt.Const((ulong)l.Size, 64), IsObject: true, Logical: true, Fields: l,
                    Exact: exact, PreExisting: true));
                string inputMemory = _s.FreshMem(name + "_mem");
                if (SharedListOf(slot.Type) is { } listed) 
                {
                    inputMemory = InputItemMemory(listed, inputMemory, name, AddressBytes,
                        nonNull: Enumerable.Range(0, args.Length).Any(k => block[k] == block[i] && RequiresRows(k)));
                    ShowSharedElements(listed, name, inputRegion, inputMemory, AddressBytes);
                }
                else if (Enumerable.Range(instance ? 1 : 0, sig.ParameterTypes.Length).Any(k => (k == i || Shared(i) && block[k] == block[i]) &&
                    StandardListOf(sig.ParameterTypes[k - (instance ? 1 : 0)]) is { } standard && standard == slot.Type))
                    inputMemory = InputItemMemory(null, inputMemory, name, ListElementBytes(SlotOf(ListElem(slot.Type!)!)), false);
                mem = mem.SetItem(inputRegion, inputMemory);
                // A constructor's object is new: its fields zero (below), not
                // objects there before.
                if (!(instance && i == 0 && !l.IsValueType && m.R.GetString(md.Name) == ".ctor"))
                    FirstIds(inputRegion, name + "_mem");
                // A class's constructor runs on the object new just made: its
                // fields zero. (A call to it but through newobj is refused.)
                if (instance && i == 0 && !l.IsValueType && m.R.GetString(md.Name) == ".ctor")
                    for (int k = 0; k < l.Size; k++)
                        _s.Defs.Append($"(assert (= ({name}_mem (_ bv{k} 64)) #x00))\n");
                _objectInputs.Add((name, l));
                args[i] = new("object", 0, null, Ref: new(inputRegion, Smt.Const(0, 64)), Null: mayBeNull ? NullInput(name) : null);
                continue;
            }
            if (slot.Kind == 't')
            {
                // A string: any length and text; null unless its type says
                // it isn't (`string`, not `string?`, in annotated code).
                Val id = _s.Fresh(name, 32);
                _stringInputs.Add(name);
                args[i] = StringOf(id);
                if (DeclaredNonNull(self, i - (instance ? 1 : 0) + 1, "System.String"))
                {
                    _s.Defs.Append($"(assert (not (= {id.Smt} (_ bv0 32))))\n");
                    args[i] = args[i] with { Null = null };
                }
                continue;
            }
            // A scalar ref is caller-owned storage. Until we can model
            // aliasing with another ref, span or field, require the other
            // arguments to be scalars passed by value.
            bool byRef = slot is { Kind: 'r', Type: null } && (trial == Trial.Pure || m.RequiresPurity(h));
            if (byRef)
            {
                if (slots.Where((_, j) => j != i).Any(s => s.Kind != 's' || IsStruct(s)))
                    throw new Unsupported("a ref argument that may alias another input");
                slot = SlotOf(sig.ParameterTypes[i - (instance ? 1 : 0)][..^1]);
                if (slot.Kind != 's' || IsStruct(slot) || slot.Number == NumberKind.Decimal)
                    throw new Unsupported("a non-scalar ref argument");
            }
            if (slot.Kind != 's')
                throw new Unsupported("a spec argument of type " + sig.ParameterTypes[i - (instance ? 1 : 0)]);
            Val v = ScalarInput(name, slot);
            if (byRef)
            {
                int region = _regions.Count;
                _regions.Add(new(name, Smt.Const((ulong)slot.Bits / 8, 64), Logical: StructOf(slot) != null));
                var offset = Smt.Const(0, 64);
                mem = StoreMem(mem.SetItem(region, ZeroMem()), region, offset, v, slot.Bits / 8);
                args[i] = new("ref", 0, null, Ref: new(region, offset));
            }
            else args[i] = v;
        }
        BindWriterInputs(objects, slots, args);
        // A union input can occupy several pooled regions. All inputs
        // follow the entry rules below, even through a wrapper field.
        AssumeStandardInputs(self, [.. sig.ParameterTypes], args, inNames, instance ? 1 : 0);
        _firstNonInput = _regions.Count;
        _entryMemory = mem;
        for (int i = instance ? 1 : 0; i < slots.Length; i++)
        {
            int seq = i + (instance ? 0 : 1);
            if (slots[i] is { Kind: 'r' or 'D', Type: { } type } &&
                (args[i].Ref is { } at && _regions[at.Mem].Fields is { IsValueType: false } || OpenName(type) == MapType))
                _annotatedInputs.Add((type, args[i], Annotations(type, structs, index => m.Nullness(h, seq, index))));
        }
        for (int i = 0; i < slots.Length; i++)
            if (slots[i].Cases is { } cases)
            {
                args[i] = CaseInput(slots[i], inNames[i], out var bits);
                int seq = i + (instance ? 0 : 1);
                if (HasCaseReference(cases))
                    _annotatedCases.Add((bits, cases, Annotations(slots[i].RequireType(), structs, index => m.Nullness(h, seq, index))));
            }
            else if (slots[i].Kind == 'J')
            {
                int seq = i + (instance ? 0 : 1);
                string type = slots[i].RequireType();
                args[i] = ChoiceInput(type, "fs_" + inNames[i][3..], DeclaredNonNull(self, seq, type), new());
                Cond valid = ValidChoice(args[i], self, seq);
                if (valid.K != true) _s.Defs.Append($"(assert {valid.Smt})\n");
            }
        ConstrainChoiceInputs();
        // The separate witness run can only return an exact failure.
        // Two positions suffice to expose a merged or split pair.
        if (_shortInputs && listSpec)
            foreach (var arg in args)
                if (arg.List is { } input)
                    _s.Defs.Append($"(assert (bvule {input.Length.Smt} (_ bv2 32)))\n");
        if (_singletonTrial)
            foreach (int region in _inputArrays)
                _s.Defs.Append($"(assert (= {_regions[region].ArrayLen!.Smt} (_ bv1 32)))\n");
        if (_shortInputs || _removalTrial || _frequencyTrial && _rollingTrial)
            foreach (int region in _inputArrays)
                _s.Defs.Append($"(assert (bvule {_regions[region].ArrayLen!.Smt} (_ bv{ShortArrayLimit} 32)))\n");
        if (_valueInputs) ConstrainDeterministicInputs(args, mem);
        // Direct arguments of an exact class have the same readonly facts
        // as objects reached through fields. Replay once per alias group,
        // after its layout is settled. A receiver may still be unfinished.
        foreach (int i in objects)
            if (_writerSample == null && !(instance && i == 0) && (!Shared(i) || First(i) == i) && args[i].Ref is { } at
                && _regions[at.Mem] is { Exact: true, Fields.IsValueType: false })
                Constructed(at.Mem, mem[at.Mem], args[i].Null);
        var pass = contracted ? new Pass { Where = where, Result = FreshResult(sig.ReturnType) } : null;
        if (infer && interfaces == null && derived == null && AliasCases == 1 && names.Count == args.Length)
            _inference = new(instance ? names[1..] : names, instance ? args[1..] : args, sig, pass?.Result, trial == Trial.Contracts);
        // Objects given in hold their type's invariant (see InvariantOf):
        // every argument, and `this` but in a constructor or a private
        // method (which may run while its object's invariant is broken).
        Cond entry = Cond.True;
        var ownInvariant = inheritedWriter ? InvariantOf(derived!) : PreservedInvariant(self);
        Cond heldOnEntry = Cond.True;
        for (int i = 0; i < args.Length; i++)
        {
            if (slots[i].Cases is { } cases)
                foreach (var (payloadInvariant, payload) in CaseInvariants(args[i], cases))
                    entry = RunInvariant(payloadInvariant, payload, entry, mem, null, where);
            if (slots[i].Kind != 'r' || slots[i].Type is not string type || InvariantOf(type) is not { } inv)
                continue;
            // (A lambda's body on the object's own type is private, but it
            // runs when the function is called, on a finished object; so
            // does a method made into a function or an interface's method
            // implemented explicitly. A local function called directly may
            // run in the constructor.)
            if (instance && i == 0 && captured == null && (IsCtor(self) || IsPrivate(self) && !RunsFinished(self) || inv == self))
            {
                // One that may run unfinished keeps it if it held: what it
                // must show at return is that it still holds then.
                if (ownInvariant != null && !IsCtor(self))
                {
                    _quiet++;
                    try { heldOnEntry = RunInvariant(inv, args[i], Cond.True, mem, null, where); }
                    finally { _quiet--; }
                }
                continue;
            }
            entry = RunInvariant(inv, args[i], entry, mem, null, where);
        }
        if (_compareMutation || _equivalentTo != null || _rules != null || trial == Trial.Pure || m.RequiresPurity(h))
        {
            int receiverRegion = IsCtor(self) ? args[0].Ref?.Mem ?? throw new Unsupported("a constructor with an unknown receiver") : -1;
            _purity = new WriteFrame(mem) { Pure = true, Receivers = [receiverRegion] };
            _frames.Push(_purity);
        }
        var checks = noThrow ? BodyChecks.NoThrow : BodyChecks.None;
        if (TypedThrows) checks |= BodyChecks.TypedThrows;
        if (trial == Trial.NoAlloc || m.HasAttribute(h, "NoAllocAttribute")) checks |= BodyChecks.NoAlloc;
        if (m.HasAttribute(h, "NoOverflowAttribute")) checks |= BodyChecks.NoOverflow;
        Val? receiver = captured == null ? null : args[0];
        if (captured != null && receiver != null)
        {
            // Each closure proves preservation starting from a valid object.
            // Consumers of that invariant must check all such callbacks.
            AssumesInvariant.Remove(captured);
            args[0] = ClosureReceiver(self, captured, receiver);
        }
        if (ChecksInitialization(self))
            _initializing = args[0].Ref?.Mem ?? throw new Unsupported("a constructor with several receiver types");
        if (interfaces != null)
        {
            foreach (var rule in interfaces)
            {
                var spec = new Pass { Where = where, Interface = Short(rule.Slot.Key) };
                Cond allowed = InterfaceEntry(rule, spec, args, entry, mem);
                _interfaceEntries.Add((rule, spec, allowed));
                _interfaceDomain = _s.Or(_interfaceDomain, allowed);
            }
            // Preserve the independent domain of an existing proof. A method
            // selected only as an implementation owes each interface its own
            // inputs, including when the domains are disjoint.
            if (caller == null && !contracted && !m.HasAttribute(h, "ProveAttribute") && _purity == null
                && checks == BodyChecks.None && !makes && captures.Count == 0 && !ChecksArguments(self))
                entry = _interfaceDomain;
        }
        if (taskSpec && (pass != null || instance && !managedTask || interfaces != null || checks != BodyChecks.None || _purity != null
            || _rules != null || _equivalentTo != null || _deterministic))
            throw new Unsupported("use a separate task spec without other proof markers or contract blocks");
        var rets = taskSpec ? RunZeroTask(self, args, entry, mem, checks, root: true, managed: managedTask)
            : Run(self, args, [], entry, mem, pass, checks: checks, root: true,
            trace: Explain ? ProofPath.Start : null);
        CheckSetupCompletion(rets);
        CheckPreconditions();
        if (pass != null && !TrustedContract(self) && OpenName(sig.ReturnType) is ResultType or OptionType or ValueOptionType)
            (_normalReturns, _caseReturnType) = (rets, sig.ReturnType);
        if (_mustThrow != null) CheckThrowExits(rets, where);
        if (_rules != null) CheckDecisionTable(rets);
        if (_inference != null) _inference.Returns = rets;
        if (_equivalentTo != null)
            CheckEquivalent(args, mem, entry, rets, sig.ReturnType);
        if (_compareMutation)
        {
            int mutantChecks = _obligations.Count;
            _mutation = null;
            // Both runs take the same Requires. Check the mutant's own
            // postconditions separately, so they cannot mask a difference.
            var originalPass = pass == null ? null : new Pass { Where = where, Result = FreshResult(sig.ReturnType) };
            var original = Run(self, args, [], entry, mem, originalPass);
            var defined = DefinedExecution();
            CompareNullThrows(mutantChecks, original);
            // A joined error list can need several feasibility queries per
            // item. Let the plain-text trial look for a witness first.
            if (_sameStringLoad != true)
            {
                if (_plainTextLimit == null && _shortScans.Count > 0 && _hasScalarTable && _runePredicates.Count > 0)
                    _compareScanResults = () => CompareReturns(rets, original, sig.ReturnType, Comparison.Mutation, defined);
                else
                    CompareReturns(rets, original, sig.ReturnType, Comparison.Mutation, defined);
            }
            pass = null;
        }
        // Use the actual return when scalar equality loses information.
        // DateTimeOffset equality compares instants, but Ensures can also
        // observe the offset on this particular return path.
        bool useReturnedValue = pass?.Result is { } model && (model.OffsetTicks != null ||
            model.Option != null || model.Case != null || model.Items != null ||
            model.Strings != null || model.Obj != null || model.Span?.Id != null || model.List != null || model.Table != null);
        void CheckReceiver(Return exit, bool exceptional)
        {
            if (captured != null && receiver != null)
                RunInvariant(InvariantOf(captured) ?? throw new Unsupported("missing closure invariant"), receiver, exit.Path, exit.Mem, $"breaks the invariant of captured {TypeShort(captured)}", where, self, exit.ReturnPc);
            // A failed constructor has no finished receiver to hand back.
            if (ownInvariant != null && !(exceptional && IsCtor(self)))
                RunInvariant(ownInvariant, args[0], _s.And(exit.Path, heldOnEntry), exit.Mem,
                    $"breaks the invariant of {TypeShort(owner)}", where, self, exit.ReturnPc, receiverType: owner);
        }
        foreach (var exit in _exceptionalExits)
            CheckReceiver(exit, exceptional: true);
        foreach (var ret in rets)
        {
            CheckInterfaceReturns(args, ret);
            if (taskSpec && ReferenceEquals(ret.Value, CanceledTask))
                _obligations.Add(new(ret.Path, Cond.False, "returns a canceled task", where, self, -1, Trace: ret.Trace));
            else if (returnsBool)
            {
                var value = ret.RequireValue();
                if (taskSpec) value = value.Awaited ?? throw new Unsupported("missing Boolean task result");
                _obligations.Add(new(ret.Path, _s.NonZero(value), "returns false", where, self, ret.ReturnPc, Trace: ret.Trace));
            }
            if (_initializing >= 0)
                CheckInitialized(self, _initializing, ret, where);
            CheckReceiver(ret, exceptional: false);
            if (pass is null)
                continue;
            // The contract block again, after this return: its Ensures, of
            // the value returned and the memory left.
            pass.After = true;
            // An object returned is the result itself (it may be one made
            // here, which no fresh reference could stand for).
            if (useReturnedValue)
                pass.Result = ret.Value;
            Cond path = pass.Result is null || useReturnedValue ? ret.Path : _s.And(ret.Path, _s.Compare("=", pass.Result, ret.RequireValue()));
            // An exception evaluating Ensures is a contract failure, even
            // when the method body is permitted to throw that same type.
            var postChecks = TypedThrows ? (checks & ~BodyChecks.TypedThrows) | BodyChecks.NoThrow : checks;
            _checkingResult = _normalReturns != null;
            // The contract block itself has no coverage points. Helpers
            // expanded to check this return do, on this return path only.
            try { Run(self, args, [], path, ret.Mem, pass, checks: postChecks, trace: ret.Trace, trackCalleesOnly: true); }
            finally { _checkingResult = false; }
            // Callers take what it returns as non-null when its type says so
            // (Invoke): it must be.
            if (ret.Value is { } rv && (rv.Items != null || rv.Choice != null || rv.Row != null || rv.Strings != null || rv.List != null || rv.Table != null || rv.Ref is not null || rv.Obj is not null || rv.Span is not null || rv.Smt == "mixed" || rv.IsNullLiteral)
                && DeclaredNonNull(self, 0, sig.ReturnType) && Smt.NullOf(rv) is { K: not false } retNull)
                _obligations.Add(new(_s.And(ret.Path, retNull), Cond.False, $"returns null, but its return type {TypeShort(sig.ReturnType)} says it can't", where, self, -1));
            if (ret.Value is { Choice: not null } result && IsChoiceType(sig.ReturnType))
                _obligations.Add(new(ret.Path, ValidChoice(result, self, 0),
                    "returns a null choice payload", where, self, -1, Trace: ret.Trace));
            if (ContractResultSlot(self, sig.ReturnType)?.Cases is { } cases)
                CheckResultPayloads(self, ret, cases, where);
            // Invoke assumes the declared result type's invariant, even
            // for a field or a private helper returning an unfinished this.
            // A receiver check covers it only if unconditional and at least as strong.
            if ((ret.Value?.Obj is not null || ret.Value?.Ref is not null)
                && InvariantOf(sig.ReturnType) is { } resultInvariant
                && !(IncludesInvariant(ownInvariant, resultInvariant) && heldOnEntry.K == true
                    && args[0].Ref is { } self0 && ret.Value.Ref?.Mem == self0.Mem))
                RunInvariant(resultInvariant, ret.Value, ret.Path, ret.Mem, $"the {TypeShort(sig.ReturnType)} it returns breaks its invariant", where);
        }
        if (_havocs != 0 && _foldObjects.Count != 0)
            throw new Unsupported("a reference fold accumulator and a call or loop that may change its fields");
        if (_havocs != 0 && _regions.Any(r => ArrayLayout(r.ArrayOf) is { IsValueType: false }))
            throw new Unsupported(RowObjectHavoc);
        // An argument belongs to the caller even when the result is void
        // or the parameter was reassigned. Check the original reference.
        for (int i = instance ? 1 : 0; i < args.Length; i++)
        {
            if (slots[i].Cases is { } cases && WritesMemory(self))
                foreach (var (payloadInvariant, payload) in CaseInvariants(args[i], cases))
                    foreach (var ret in rets.Concat(_exceptionalExits))
                        RunInvariant(payloadInvariant, payload, ret.Path, ret.Mem,
                            $"breaks the invariant of argument {InputName(inNames[i])}", where);
            if (slots[i].Kind == 'r' && ArgumentInvariant(slots[i].Type) is { } inv && WritesMemory(self))
                foreach (var ret in rets.Concat(_exceptionalExits))
                {
                    // A direct return already checked this same invariant.
                    if (contracted && ownInvariant == null && ret.Value == args[i] && sig.ReturnType == slots[i].Type)
                        continue;
                    RunInvariant(inv, args[i], ret.Path, ret.Mem,
                        $"breaks the invariant of argument {InputName(inNames[i])}", where);
                }
        }
        if (_regions.Any(r => r.PreExisting && r.ArrayOf is not null && _listStorage.Any(a => a.Bytes == r.ElemBytes)))
            throw new Unsupported("a list may share its backing array with an array input or field");
        if (_deterministic)
            CheckDeterminism(args, mem, entry, rets, sig.ReturnType, contracted);
    }

    Frame CreateFrame(MethodRef method, string[] typeArgs, ImmutableDictionary<int, string> mem,
        Pass? pass = null, ImmutableDictionary<int, string>? lambdaEntry = null, BodyChecks checks = BodyChecks.None,
        ProofCaller? caller = null, ProofPath? trace = null, bool root = false,
        bool concurrentWorker = false, bool asyncMoveNext = false, bool closureParameter = false, bool sequential = false)
    {
        Module m = method.M;
        var md = m.R.GetMethodDefinition(method.H);
        if (md.RelativeVirtualAddress == 0)
            throw new Unsupported("no IL body: " + method.Key);
        // The initializer must be safe to run before this method. A
        // sentinel need not have a model here. StaticField still requires
        // one if the method actually reads it.
        if (m.R.GetString(md.Name) != ".cctor" && !(_cctorOf == md.GetDeclaringType() && _cctorModule == m)
            && Statics(m, md.GetDeclaringType()) is null && !OnlySentinel(m, md.GetDeclaringType()) && !OnlyUnionTags(m, md.GetDeclaringType()))
            throw StaticInitializationError(m, md.GetDeclaringType());
        KeepPlaceholderPrivate(method, pass);
        var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
        if (!sequential && !asyncMoveNext && body.ExceptionRegions.Length > 0 && (!concurrentWorker || body.ExceptionRegions.Any(r => r.Kind != ExceptionRegionKind.Finally)))
            throw new Unsupported("try blocks in " + method.Key);
        var f = new Frame { Method = method, Regions = body.ExceptionRegions, Il = body.GetILReader(), TypeArgs = typeArgs, Pass = pass, Root = root, Checks = checks, Caller = caller };
        if (pass is { After: false })
            pass.Entry = mem;
        if (lambdaEntry is not null)
        {
            f.LambdaEntry = lambdaEntry;
            f.OldSites = LambdaOldSites(m, f.Il);
            if (f.OldSites.Count > 0) _predicateSnapshots[method] = f.OldSites;
        }
        if (_tracksEffects || pass is { BlockOnly: true } || trace != null && pass is not null)
            f.BlockEnd = Contracts(method).BlockEnd;
        if (root && (_entrySites.Count > 0 || checks != BodyChecks.None))
        {
            f.PreconditionsEnd = PreconditionsEnd(f);
            // An Ensures after a guard extends the contract block across
            // executable code. Keep the guard's body checks on that prefix.
            if (f.TypedThrows && f.PreconditionsEnd > 0)
                f.ExecutableGuardsEnd = Contracts(method).GuardEnd;
            _entrySites.RemoveWhere(pc => pc >= f.PreconditionsEnd);
        }
        var ownerArgs = typeArgs.Length > 0 && m.R.GetTypeDefinition(md.GetDeclaringType()).GetGenericParameters().Count > 0
            && (RecordState(DeclaringType(method)) || WrapperPayload(DeclaringType(method)) != null || GenericUnionRoot(DeclaringType(method)) != null) ? typeArgs : null;
        f.LocalSlots = body.LocalSignature.IsNil ? []
            : m.R.GetStandaloneSignature(body.LocalSignature).DecodeLocalSignature(new TypeText(m), ownerArgs)
                .Select(t => LocalSlot(Subst(t, typeArgs), m.IsFSharp && body.LocalVariablesInitialized)).ToArray();
        var sig = md.DecodeSignature(new TypeText(m), ownerArgs);
        if (f.NoOverflow)
        {
            string resultType = Primitive(Subst(sig.ReturnType, typeArgs));
            if (resultType is "Int32" or "UInt32" or "Int64" or "UInt64" or "IntPtr" or "UIntPtr")
                f.ReturnView = ScalarLayout.ViewOf(ScalarSlot(resultType).Signed);
        }
        f.ArgSlots = sig.ParameterTypes.Select(t => CallSlot(Subst(t, typeArgs), closureParameter)).ToArray();
        // An instance method's argument 0 is `this`: a ref to the object, or
        // to the struct.
        if ((md.Attributes & MethodAttributes.Static) == 0)
            f.ArgSlots = [new Slot(0, 0, false, 'r') { Type = m.TypeName(md.GetDeclaringType()) }, .. f.ArgSlots];

        f.ArgRegion = Enumerable.Repeat(-1, f.ArgSlots.Length).ToArray();
        f.LocalRegion = Enumerable.Repeat(-1, f.LocalSlots.Length).ToArray();
        if (sequential) UseItemLoops(f);
        return f;
    }

    Val[] InitialLocals(Frame f) => f.LocalSlots.Select(l => l.StackWidth < 0 ? new Val("unsupported: " + l.Why, -1, null) : Zero(l)).ToArray();

    // Runs a method on these arguments, under this path and memory; returns
    // each way it returns.
    List<Return> Run(MethodRef method, Val[] args, string[] typeArgs, Cond entry, ImmutableDictionary<int, string> mem, Pass? pass = null,
        ImmutableDictionary<int, string>? lambdaEntry = null, BodyChecks checks = BodyChecks.None,
        ProofCaller? caller = null, ProofPath? trace = null, bool root = false, bool inline = false, ZeroCall? regionCall = null, int predicateDepth = 0,
        bool trackPoints = false, bool trackCalleesOnly = false, bool findHead = false)
    {
        if (_catchSite != null && !inline)
            throw new Unsupported("an indirect or summarized call inside a try block");
        if (_calls.Count > MaxDepth)
            throw new Unsupported("calls nest too deep (recursion?) in " + method.Key);
        Module m = method.M;
        Interpreted.Add(method);
        var f = CreateFrame(method, typeArgs, mem, pass, lambdaEntry, checks, caller, trace, root,
            closureParameter: method == _self && args.FirstOrDefault()?.Clo != null, sequential: true);
        f.PredicateDepth = predicateDepth;
        if (EditorPoints != null && (trackCalleesOnly || (root || trackPoints) && pass is not { BlockOnly: true }))
        {
            // Temporary specs start outside the measured assembly. Follow expanded calls into it.
            f.TrackPoints = true;
            if (!trackCalleesOnly) f.Points = EditorPoints.For(method);
        }
        var handlers = ReadHandlers(f);
        if (_grid != null && method != _self && args.Any(a => ReferenceEquals(a, _grid.Input)))
            return CheckGridTraversal(f, args, entry, mem);

        if (root && _mustThrow != null && f.PreconditionsEnd == 0) Admit(f, entry);

        if (pass is { After: false } && Recursive(method))
            SequenceMeasure(f, args, entry);

        // Arguments and locals whose address is taken live in memory of their own.
        var locals = InitialLocals(f);
        var addresses = AddressTaken(f.Il, f);
        foreach (var (isArg, index, ticks) in addresses)
        {
            if (isArg && ReferenceEquals(args[index], ScratchToken)) continue;
            Slot slot = isArg ? f.ArgSlots[index] : f.LocalSlots[index];
            if (slot.Kind == 'B' && !isArg && f.LocalRegion[index] < 0)
            {
                mem = mem.SetItem(f.LocalRegion[index] = InlineBuffer(slot, $"{Short(method.Key)} local {index}"), ZeroMem());
                continue;
            }
            if (slot.Kind != 's' || (isArg ? f.ArgRegion : f.LocalRegion)[index] >= 0)
                continue; // a span's address is only the receiver of its own members
            _regions.Add(new($"{Short(method.Key)} {(isArg ? "argument" : "local")} {index}", Smt.Const((ulong)slot.Bits / 8, 64), Logical: StructOf(slot) != null, Fields: IsStruct(slot) ? LayoutOf(slot.RequireType()) : null));
            int region = _regions.Count - 1;
            (isArg ? f.ArgRegion : f.LocalRegion)[index] = region;
            if (ticks && !addresses.Any(a => a.IsArg == isArg && a.Index == index && !a.Ticks))
                _privateTickSlots.Add(region);
            mem = mem.SetItem(region, ZeroMem());
            if (isArg)
                mem = StoreMem(mem, region, Smt.Const(0, 64), args[index], slot.Bits / 8);
        }

        if (root) RememberReferences(f, args);
        var loops = pass is not { BlockOnly: true } && (_loopMethods.Contains(method) || f.ItemLoops.Count != 0) ? ReadLoops(f) : null;
        // Scan shortcuts recognize the original IL. A changed predicate
        // must execute its own branches, including the loop header.
        bool editedPredicate = predicateDepth != 0 || _mutation?.Scope is { } scope &&
            method == scope.Clause.Method && pass is { After: true, CallSite: null };
        if (editedPredicate && loops != null) throw new Unsupported("induction inside an edited predicate");
        var watched = !editedPredicate && _shortInputs && pass == null && handlers.Length == 0 && !m.IsFSharp ? WatchedScan(f, args) : null;
        State? previousVisit = null;
        if (_shortInputs && loops != null)
            throw new Unsupported("explicit induction in a short input search");
        if (!editedPredicate && !_shortInputs && loops is null && handlers.Length == 0 && pass is not { BlockOnly: true })
        {
            using var measurement = _solver.Profile?.Measure(CheckProfile.Phase.LoopInference);
            loops = InferLoops(f, args);
        }
        if (_tracksEffects && (loops != null || predicateDepth != 0))
            throw new Unsupported("call tracking and stateful models require sequential calls without loop induction or predicates");
        var code = !editedPredicate && handlers.Length == 0 && m.IsFSharp && loops is null ? Instructions(f, annotated: false, forwardSwitches: true) : null;
        var scans = code is null || code.Any(x => x.SwitchTargets != null) ? null : PredicateScans(f, code);
        var aggregates = code is null ? null : AggregateLoops(f, code);
        var reductions = code is null ? null : ReductionLoops(f, code);
        var listFolds = code is null ? null : ListFoldLoops(f, code);
        bool ownFrame = pass is { After: false, CallSite: null } && _framedMethods.Contains(method);
        if (ownFrame && pass != null)
            _frames.Push(pass.Writes = new WriteFrame(pass.Entry));
        _calls.Push(method.Key);
        var rets = new List<Return>();
        var pending = new SortedDictionary<int, List<State>>();
        var visits = new Dictionary<int, int>();
        int sourcePc = 0;
        // Enable a bounded amount of extra solver work once per proof,
        // including projections called after the comprehension has closed.
        if (_collectorChecksLeft < 0 && m.IsFSharp && f.LocalSlots.Any(slot => slot.Kind == 'Y'))
            _collectorChecksLeft = 96;
        void Add(State st)
        {
            if (st.Path.K == false)
                return;
            // For a validated List.find loop the singleton's back edge
            // means "no match here". Only a matching head reaches ret.
            // The enclosing scan handles exhaustion of the whole list.
            if (findHead && st.Pc == 0 && visits.Count != 0) return;
            // Prune infeasible back edges before expanding another body in
            // the short search, especially for nested loops.
            if (_shortInputs && st.Pc <= sourcePc && visits.Count != 0 && !Feasible(st.Path))
                return;
            if (root && _rules != null && visits.Count != 0 && st.Pc <= sourcePc &&
                _rules.Keys.Any(site => st.Pc <= site && site <= sourcePc))
                throw new Unsupported("Prove.Rule inside a loop");
            if (sourcePc < f.PreconditionsEnd && st.Pc >= f.PreconditionsEnd)
                Admit(f, st.Path);
            // Each unrolled queue insertion adds a candidate to every
            // subsequent head read. Discard impossible back edges early
            // before the ordinary sixteenth-visit check. Keep unknowns.
            if (!_shortInputs && st.Pc < sourcePc && st.Path.K == null && _queues.Count != 0 &&
                _queueChecksLeft > 0 && st.Mem.Values.Any(_queues.ContainsKey))
            {
                _queueChecksLeft--;
                if (Answer(st.Path, limitMs: 100) == "unsat") return;
            }
            // An impossible iteration can add a record to a comprehension.
            // A later selector can also split on an impossible receiver
            // and merge incompatible field addresses. Check both before
            // joining, keeping the path on timeout or an unknown answer.
            if (_collectorChecksLeft > 0 && st.Path.K == null && visits.Count != 0 &&
                (st.Pc < sourcePc || st.Pc == sourcePc && st.Resolved))
            {
                // Re-entering a selector loop can replicate every division.
                // Spend more of the same budget on those back edges.
                int units = _ratios.Count > 0 && st.Pc < sourcePc ? Math.Min(4, _collectorChecksLeft) : 1;
                _collectorChecksLeft -= units;
                if (Answer(st.Path, limitMs: 150 * units) == "unsat") return;
            }
            if (!pending.TryGetValue(st.Pc, out var list))
                pending[st.Pc] = list = new();
            list.Add(st);
        }
        if (regionCall != null) f.CatchResults = true;
        // A copy: starg changes this run's arguments, not the caller's array,
        // which a contract's pass after the body reads again (an Ensures
        // speaks of the arguments as passed, as its callers see them).
        var initial = new State { Pc = 0, Trace = trace, Zero = regionCall?.Current, Path = entry,
            Args = (Val[])args.Clone(), Locals = locals, Stack = new(), Mem = mem };
        // A constructor may run before the first field assignment in the frame.
        if (initial.Zero == null && f.LocalSlots.Length != 0) RegionLocal(f, initial, 0, f.LocalSlots[0]);
        Add(initial);

        while (pending.Count > 0)
        {
            _solver.Budget.ThrowIfCancellationRequested();
            var (pc, all) = pending.First();
            pending.Remove(pc);
            // Keep concrete scalar fields of stacked pairs when another
            // branch cannot reach this join. Unknown paths stay live.
            if (_pairChecksLeft > 0 && all.Count > 1 && _indices.Count == 0)
                all.RemoveAll(s => DeadPairPath(s));
            // Keep resolved objects on separate paths.
            var merged = all.Where(s => !s.Resolved).ToList();
            var states = all.Where(s => s.Resolved).ToList();
            // Keep distinct slice locations and F# closure environments
            // apart until the values they produce can be merged.
            foreach (var group in merged.GroupBy<State, string>(handlers.Length == 0 && !f.CatchResults ? MergeKey : HandlerMemories).Reverse())
                states.Insert(0, Merge(group.ToList()));
            int n = visits[pc] = visits.GetValueOrDefault(pc) + 1;
            _solver.Profile?.Visit(method, pc, n, states.Count);
            if (watched?.Header == pc)
            {
                previousVisit = ObserveScan(f, watched, states, previousVisit);
                if (previousVisit?.Path.K == false) continue;
            }
            foreach (State st in states)
                RunOne(st, pc, n);
        }
        _calls.Pop();
        if (ownFrame) _frames.Pop();
        if (loops != null && pass == null && !root && rets is [var result] &&
            args is [var source, ..] && (args.Length == 1 || args.Length == 2 && f.ArgSlots[1] == ScalarSlot("Int32")))
            RememberPrefixTable(source, result);
        if (pass is not { BlockOnly: true } && _rows.Count != 0)
            CheckRowReturns(method, args, typeArgs, mem, rets);
        return rets;

        void RunOne(State st, int pc, int n)
        {
            sourcePc = pc;
            if (regionCall != null) regionCall.Current = st.Zero!;
            // A loop bounded by a symbolic value (a span's length under an
            // Assume) unrolls on paths Z3 can rule out: ask now and then.
            // At every instruction, not only at loops' heads: a loop of a
            // few rounds never reaches 16 there, and without the pruning
            // Base64's RoundTrip grows past what Z3 answers.
            if (n % 16 == 0 && !Feasible(st.Path))
                return;
            if (n == 16)
            {
                if (_shortInputs) throw new Unsupported("short input search exceeded its visit limit");
                SearchShortInputs();
            }
            if (f.Pass is { BlockOnly: true } && pc >= f.BlockEnd)
            {
                // The end of the contract block: the method returns its Result.
                rets.Add(new(st.Path, f.Pass.Result, st.Mem));
                return;
            }
            if (n > Limit && _constructing > 0)
            {
                _quietDoubts++;
                return;
            }
            if (n > Limit)
            {
                _obligations.Add(new(st.Path, Cond.False, $"a loop still runs after {Limit} rounds", Where(method, pc), method, pc));
                return;
            }
            // A contract pass skips the parts of the block that speak of the
            // other side of the body: not run at all, so they neither fail
            // nor narrow its paths (a.Balance in an Ensures would drop a
            // null a before the body could fail on it).
            if (f.Pass is not null && SkipContractPart(method, f.Pass, st))
            {
                Add(st);
                return;
            }
            if (f.Points != null) VisitPoint(f, pc, st.Path);
            if (scans is not null && scans.TryGetValue(pc, out var scan) && RunScan(scan, f, st, Add, rets))
                return;
            if (aggregates is not null && aggregates.TryGetValue(pc, out var aggregate) && RunAggregate(aggregate, f, st, Add))
                return;
            if (reductions is not null && reductions.TryGetValue(pc, out var reduction) && RunReduction(reduction, f, st, Add))
                return;
            if (listFolds is not null && listFolds.TryGetValue(pc, out var fold)
                && (!fold.RowSum || _indices.Count == 0 && st.Locals[fold.Total].K == 0 &&
                    st.Locals[fold.Cursor].List is { Keep: null, RowTotal: not null })
                && !(fold.CallsFunction && st.Locals[fold.Cursor].List is { Keep: null, Length.K: <= ExactItems }))
            {
                RunListFold(fold, f, st, Add);
                return;
            }
            if (f.ItemLoops.Count != 0 && CopiesItems(f, st, pc, Add)) return;
            if (loops is not null && loops.TryGetValue(pc, out var loop)
                && loop.Inferred?.Applicable?.Invoke(st) != false
                && (loop.Items == null || loop.Invariants.Count != 0 || InductItems(st, loop.Items)))
                ProveLoop(f, loop, st, Add, rets);
            else if (handlers.Length != 0 && handlers.Any(h => h.Protects(pc)))
            {
                var previous = _catchSite;
                _catchSite = new(handlers, st, Add, previous);
                try { Step(m, f, st, Add, rets); }
                finally { _catchSite = previous; }
            }
            else
                Step(m, f, st, Add, rets);
        }
    }

    // Only views of known collections within a proof are modelled. An interface input
    // could have an arbitrary implementation of Count or the indexer.
    static bool CollectionView(string type) => OpenName(type) is
        ReadOnlyList or ReadOnlyCount or ReadOnlyWrapper or ListInterface or CollectionInterface or SetInterface or ReadOnlySet;

    // A helper can accept a known view from its caller. Entry parameters
    // still go through ParameterSlot, which cannot invent an implementation.
    Slot CallSlot(string type, bool callback = false) =>
        // A null comparison needs no layout or invocation model. Keep the
        // normal reference checks in StoreTo and entry parameter validation.
        type.StartsWith("System.Comparison`1<", StringComparison.Ordinal) && type.EndsWith('>') &&
            IsDelegateType(OpenName(type), strict: true)
            ? new Slot(0, 0, false, 'r') { Type = type }
        : (CollectionView(type) || DictionaryView(type) || OpenName(type) == EnumerableType && !UsesZeroCore()) && type.EndsWith('>') ? LocalSlot(type) : ParameterSlot(type, callback);

    Slot LocalSlot(string type, bool initializedFSharp = false) =>
        initializedFSharp && OpenName(type) == CollectorType ? new Slot(0, 0, false, 'Y') { Type = type }
        : type == InterpolationHandler && !UsesZeroCore() ? new Slot(0, 0, false, 'H') { Type = type }
        : OpenName(type) == SegmentType && !UsesZeroCore() ?
            ArraySlot(FunctionalTypes(type)[0]) with { Type = "segment" }
        : type == StringRowsInterface ? new Slot(0, 0, false, 'D') { Type = type }
        : InlineBufferType(type) != null ? new Slot(0, 0, false, 'B') { Type = type }
        : CollectionView(type) || DictionaryView(type)
        ? new Slot(0, 0, false, 'R') { Type = type }
        : type is "Prove/Subset" or "ProveSubset" or "Prove/Scores" or "Prove/TextWindows" or "Prove/IntWindows" or "ProveScores" or "ProveTextWindows" or "ProveIntWindows" ? new Slot(0, 0, false, 'Z') { Type = type }
        : (type == RuneEnumerator || OpenName(type) == EnumerableType) && !UsesZeroCore() ? new Slot(0, 0, false, 'E') { Type = type }
        : TrySlotOf(type) ?? (OpenName(type) is IteratorType or ListEnumerator or "System.IDisposable" || ImmutableEnumerator(type)
            ? new Slot(0, 0, false, 'I') { Type = type }
            : new Slot(-1, -1, false, 'x') { Why = type });

    Val Zero(Slot l) => l.Kind switch
    {
        's' => ZeroScalar(l),
        'Y' => EmptyCollector(FunctionalTypes(l.RequireType())[0]),
        'k' => FixedToken(Cond.False),
        'H' => UnusedHandler,
        'Z' => new("uninitialized scores", 0, null),
        'V' => DefaultCase(l.RequireType()),
        // Reference locals and F# unit start as null.
        't' or 'Q' or 'D' or 'p' or 'l' or 'u' or 'P' or 'R' or 'C' or 'J' or 'W' or 'I' => NullLiteral,
        'S' when l.Type == "segment" => EmptySpan(l.ElemBytes) with { Segment = new(NullLiteral, ZeroIndex) },
        'S' => new(l.Type == "array" ? "null" : "span", 0, null, Span: new(EmptyRegion(), Smt.Const(0, 64), Smt.Const(0, 32), Math.Max(l.ElemBytes, 1)),
            Null: l.Type == "array" ? Cond.True : null),
        _ => new("null ref", 0, null, Ref: new(EmptyRegion(), Smt.Const(0, 64)), Null: l.Type is null ? null : Cond.True),
    };

    // default(Span<T>) and a null ref point into a region of no bytes.
    int _empty = -1;
    int EmptyRegion()
    {
        if (_empty < 0)
        {
            _regions.Add(new("nothing", Smt.Const(0, 64)));
            _empty = _regions.Count - 1;
        }
        return _empty;
    }

    // ------------------------------------------------------------ objects

    // A field holding an object holds its id. Objects there before the spec
    // ran (inputs, and those reached from them) have ids from 1, those it
    // makes from 2^30: a field's first contents are below that, so they
    // can't be an object made later.
    const ulong NewIds = 1UL << 30;
    Val IdOf(int region) => Smt.Const(_regions[region].PreExisting ? (ulong)region + 1 : NewIds + (ulong)region, 32);

    // An object reference's id (null as 0), or null for what isn't one.
    // A contracted row exposes identity without supplying an object
    // layout. Never export its ID to a field, a store or an object join.
    Val? ComparisonId(Val v) => v.Obj?.IdentityOnly == true
        ? new(v.Smt, 32, v.K) : ObjectId(v);

    Val? ObjectId(Val v)
    {
        if (v.Obj?.IdentityOnly == true) throw new Unsupported(RowIdentityOnly);
        if (v.IsNullLiteral)
            return Smt.Const(0, 32);
        if (v.Obj is not null && v.Ref is null)
            return new(v.Smt, 32, v.K);
        if (WholeArray(v) is int array)
        {
            Cond arrayNull = Smt.NullOf(v);
            return arrayNull.K == false ? IdOf(array) : _s.Ite(arrayNull, Smt.Const(0, 32), IdOf(array));
        }
        if (v.Ref is not { } at || at.Offset.K != 0)
            return null;
        if (at.Mem == EmptyRegion())
            return Smt.Const(0, 32);
        if (!_regions[at.Mem].IsObject)
            return null;
        Cond isNull = Smt.NullOf(v);
        return isNull.K == false ? IdOf(at.Mem) : _s.Ite(isNull, Smt.Const(0, 32), IdOf(at.Mem));
    }

    // The type a reference was declared as, or null when not known.
    string? DeclaredType(Val v)
        => v.Obj is not null && v.Ref is null ? v.Obj.Type
         : v.Ref is { } at && at.Mem != EmptyRegion() && _regions[at.Mem].IsObject ? _regions[at.Mem].Fields?.Type : null;

    int[] ObjectRegions(Val v)
        => v.Obj is not null && v.Ref is null ? v.Obj.Regions
         : WholeArray(v) is int array ? (Smt.NullOf(v).K != true ? [array] : [])
         : v.Ref is { } at && at.Mem != EmptyRegion() && Smt.NullOf(v).K != true ? [at.Mem] : [];

    // ------------------------------------------------------------ arrays

    // An array's value (Smt "array": not a span made from it, which a
    // join must keep a span): its region, or null. It is the array's
    // reference (ArrayId).
    int? WholeArray(Val v) => v.Smt == "array" ? Whole(v) : null;

    // A span from 0 to the end of an array's memory (the array or a span
    // made of it): its region, or null.
    int? Whole(Val v)
        => v is { Span: { } sp, Ref: null, Obj: null } && sp.Mem < _regions.Count && _regions[sp.Mem] is { ArrayOf: not null } r
           && sp.Start.K == 0 && sp.Length.Smt == r.ArrayLen?.Smt && sp.ElemBytes == r.ElemBytes ? sp.Mem : null;

    // A reference that is one of several arrays (ArrayFrom), or a span of
    // one of several whole arrays (kind "array span", where two met).
    static bool IsArrayRef(Val v) => v is { Obj.Type: "array" or "array span", Ref: null };

    // For Ite: an array reference, an array, a span of a whole array.
    (Val Id, int[] Regions, string? Kind)? ArrayRefOf(Val v)
    {
        if (v.Obj is { } obj && IsArrayRef(v))
            return (new(v.Smt, 32, v.K), obj.Regions, obj.Type);
        if (v.IsNullLiteral || v.Span is { } nsp && nsp.Mem == EmptyRegion() && Smt.NullOf(v).K == true)
            return (Smt.Const(0, 32), [], null);
        if (Whole(v) is not int k)
            return null;
        Cond isNull = Smt.NullOf(v);
        return (isNull.K == false ? IdOf(k) : _s.Ite(isNull, Smt.Const(0, 32), IdOf(k)), [k], v.Smt == "array" ? "array" : "array span");
    }

    // An array reference's id (null as 0), as a field holding it keeps it;
    // null for what isn't one (a part of an array, one of two spans).
    Val? ArrayId(Val v)
    {
        if (v.IsNullLiteral || v.Span is { } sp && sp.Mem == EmptyRegion() && Smt.NullOf(v).K == true)
            return Smt.Const(0, 32);
        return v is { Obj.Type: "array", Ref: null } || WholeArray(v) is not null ? ObjectId(v) : null;
    }

    // Spans passed to the spec that may be over an array a field holds
    // (Run sets it): such a field isn't modelled.
    bool _spansOverArrays;
    // Array inputs taken as separate though a caller may pass one twice
    // (AliasBlocks), and their regions: two of them mustn't be compared.
    bool _arraysApart;
    readonly HashSet<int> _inputArrays = new();
    int _poolArrays;
    // Pool arrays shown in a counterexample: their name there.
    readonly Dictionary<string, string> _arrayNames = new();

    // Identity can be tested before dereferencing a field, even after a
    // conditional has joined arrays of different types. Exclude incompatible
    // ids on the paths that read them. Null is common to every array type.
    readonly Dictionary<string, List<(Cond Path, Val Id)>> _arrayFieldIds = new();
    void ConstrainArrayType(Cond path, Val id, string elem)
    {
        for (int k = 0; k < _regions.Count; k++)
            if (_regions[k].ArrayOf is string type && type != elem)
                _s.Defs.Append($"(assert (=> {path.Smt} (not (= {id} {IdOf(k)}))))\n");
        foreach (var (other, reads) in _arrayFieldIds)
            if (other != elem)
                foreach (var (seen, previous) in reads)
                    _s.Defs.Append($"(assert (=> (and {path.Smt} {seen.Smt} (= {id} {previous})) (= {id} (_ bv0 32))))\n");
        if (!_arrayFieldIds.TryGetValue(elem, out var fields))
            _arrayFieldIds[elem] = fields = [];
        fields.Add((path, id));
    }

    // A reference read from a field holding an array: null, an array a
    // field can hold already modelled (an input's, one met in another
    // field, one the spec made and stored), or one not seen yet (while
    // there are fewer than PoolLimit of its element type). An array
    // reference (Obj of type "array"), split into its arrays where it is
    // used.
    Val ArrayFrom(Cond path, Val id, Slot slot, string where)
    {
        if (_constructing > 0)
            throw new Unsupported("a constructor that reads an array field");
        if (_spansOverArrays)
            throw new Unsupported("an array field, where a span input may be over it: mark the spec [SeparateInputs] if what it calls requires it isn't");
        string element = slot.Elem ?? throw new Unsupported("missing array element type");
        string elem = ArrayElem(element);
        ConstrainArrayType(path, id, elem);
        if (ArrayLayout(element) is { } row)
            CheckFieldRows(path, id, row);
        string key = where + " array " + elem;
        if (_loaded.TryGetValue(key, out Val? known))
            return known;
        var regions = new List<int>();
        for (int k = 0; k < _regions.Count; k++)
            if (_regions[k].ArrayOf == elem && _regions[k].ElemBytes == slot.ElemBytes && (_regions[k].PreExisting || _escapedAll || _escaped.Contains(k)))
                regions.Add(k);
        string? beyond = null;
        int n = _pooled.GetValueOrDefault("array " + elem);
        if (n >= PoolLimit)
            beyond = $"reaches more {TypeShort(element)}[] arrays than the {PoolLimit} modelled{PoolHint}";
        else
        {
            _pooled["array " + elem] = n + 1;
            regions.Add(MakeArray(elem, slot));
        }
        Val v = new(id.Smt, 0, id.K, Null: _s.Compare("=", id, Smt.Const(0, 32)), Obj: new(regions.ToArray(), beyond, "array"));
        _loaded[key] = v;
        return v;
    }

    // An array there before the spec ran, first met in a field: any
    // length, any contents, in memory of its own (its first memory every
    // state's until one writes it).
    int MakeArray(string elem, Slot slot)
    {
        int elemBytes = slot.ElemBytes;
        bool logical = LogicalArray(slot.Elem);
        string name = $"arr{_regions.Count}";
        Val len = _s.Fresh(name + "_len", 32);
        // Logical field bytes can differ from both padded structs and references.
        // Apply physical length limits just as for a direct array parameter.
        BoundArrayLength(len, ArrayStorageBytes(slot) ?? 1);
        Val size = ScaledBytes(len, elemBytes);
        if (nativeWidth < 64 && !logical)
            _s.Defs.Append($"(assert (bvult {size.Smt} (_ bv{1UL << nativeWidth} 64)))\n");
        string shown = $"array #{++_poolArrays}";
        _regions.Add(new(shown, size, Logical: logical, PreExisting: true, ArrayOf: elem, ArrayLen: len, ElemBytes: elemBytes));
        int region = _regions.Count - 1;
        string fn = InputRowMemory(_s.FreshMem(name + "_mem"), slot);
        _poolMem[region] = fn;
        _spanInputs.Add(new(name, elemBytes, fn, null, elem));
        if (SharedOf(slot.Elem) is { } sharedRows) ShowSharedElements(sharedRows, name, region, fn);
        if (FrameworkRune(slot.Elem)) _runeInputs.Add(name);
        _arrayNames[name] = shown;
        return region;
    }

    // Array.zeroCreate can return a cached empty array. The same region
    // still denotes itself, but two ids needn't denote different arrays.
    void CheckEmptyIdentity(int[] xs, int[] ys)
    {
        if (xs.Any(x => ys.Any(y => x != y && (_regions[x].SharedEmpty || _regions[y].SharedEmpty))))
            throw new Unsupported("a possibly shared empty array compared by reference");
    }

    ulong MaxElements(ulong countLimit, int stride) =>
        StorageLayout.ArrayLimit(nativeWidth, nativeWidth == 32 && UsesZeroCore(), countLimit, stride);

    // All input arrays are single-dimensional vectors. Spans can also
    // point at native memory, so only arrays have the CLR count bound.
    void BoundArrayLength(Val length, int stride)
    {
        ulong limit = MaxElements(UsesZeroCore() ? int.MaxValue : MaxArrayLength, stride);
        _s.Defs.Append($"(assert (bvule {length.Smt} (_ bv{limit} 32)))\n");
    }

    // Reserve at least the 32-bit CLR object header, method table pointer
    // and length. This checks representability, not available heap space.
    ulong MaxPayload() => StorageLimits.MaxPayload(nativeWidth, nativeWidth == 32 && UsesZeroCore());
    ulong NativeLimit => ConstantBits.Mask(nativeWidth);
    ulong ArrayHeader => StorageLimits.HeaderBytes(nativeWidth, nativeWidth == 32 && UsesZeroCore());

    // A signed conversion after ldlen can turn a managed length above
    // 32767 into a negative Int32. Summaries that consume ldlen must
    // check it too, before substituting the full length for the loop bound.
    Val ReadArrayLength(State st, Val array, Frame f, int pc, Cond? isNull = null)
    {
        if (array.Copy is { } copy)
        {
            UseCopies(st, copy.Regions, f, pc, copy.Selected);
            return copy.Values.Length;
        }
        Val length = array.Strings?.Length ?? array.Span?.Length ?? throw new Unsupported("ldlen of something not an array");
        UseArray(st, array.Strings?.Region ?? array.Span!.Mem, f.Method, pc, isNull is null ? null : _s.Not(isNull));
        if (nativeWidth != 16) return length;
        Cond fits = _s.Compare("bvule", length, Smt.Const((ulong)short.MaxValue, length.Width));
        // A null array converts to an empty span without reading its length.
        NumericGuard(st, _s.Or(isNull ?? Cond.False, fits),
            "reads an array length outside the signed 16-bit range", f, pc);
        return length;
    }

    void CheckPayload(State st, Val length, int stride, MethodRef method, int pc)
    {
        if (nativeWidth == 64) return;
        Cond fits = _s.Compare("bvule", ScaledBytes(length, stride), Smt.Const(MaxPayload(), 64));
        Oblige(st, fits, "makes an array too large for the target address space", method, pc);
        st.Path = _s.And(st.Path, fits);
    }

    // A new array of n elements of this type, all zero (newarr, F#'s
    // Array.zeroCreate).
    Val NewArray(State st, string elemType, Val n, MethodRef method, int pc, bool shareEmpty = false, bool listRows = false)
    {
        // A negative length throws OverflowException; one that doesn't
        // fit 32 bits isn't modeled.
        Oblige(st, _s.Compare("bvsge", n, Smt.Const(0, n.Width)), "makes an array of negative length", method, pc);
        Val len = _s.Resize(n, 32, true);
        if (n.Width > 32)
            Oblige(st, _s.Compare("bvsle", n, Smt.Const(int.MaxValue, n.Width)), "makes an array too long", method, pc);
        bool strings = elemType is "String" or "System.String";
        Cond fits = _s.Compare("bvule", len, Smt.Const(MaxArrayLength, 32));
        Oblige(st, _s.Or(_s.Compare("bvslt", n, Smt.Const(0, n.Width)), fits),
            strings ? "makes a string array too long" : "makes an array longer than Array.MaxLength", method, pc);
        st.Path = _s.And(st.Path, fits);
        if (strings)
        {
            CheckElementName(elemType);
            CheckPayload(st, len, StringStride, method, pc);
            return NewStrings(st, len, ZeroMem());
        }
        if (listRows) return NewListArray(st, elemType, len, method, pc);
        Slot array = ArraySlot(elemType);
        int stride = array.ElemBytes;
        if (StorageLayout.TrackAllocation(nativeWidth, len.K == 0))
        {
            int? strideBytes = ArrayStorageBytes(array);
            // A CLR array's component size fits in an unsigned 16-bit field.
            // Use its maximum only when even that payload fits. Never use
            // the bound for an input length, a byte offset or a failure.
            if (strideBytes == null && (nativeWidth != 32 || UsesZeroCore() ||
                len.K is not ulong count || count > MaxPayload() / ushort.MaxValue))
                throw new Unsupported("the physical size of a struct array element " + elemType);
            int physical = strideBytes ?? ushort.MaxValue;
            CheckPayload(st, len, physical, method, pc);
            StartArray(st, _regions.Count, len, physical, upperBound: strideBytes == null);
        }
        _regions.Add(new($"new {stride}-byte array at {Where(method, pc)}", ScaledBytes(len, stride),
            Logical: array.Elem == "Decimal" || LogicalArray(array.Elem), ArrayOf: ArrayElem(array.Elem), ArrayLen: len, ElemBytes: stride,
            SharedEmpty: StorageLayout.SharedEmpty(shareEmpty, len.K.HasValue, len.K.GetValueOrDefault())));
        st.Mem = st.Mem.SetItem(_regions.Count - 1, ZeroMem());
        return new("array", 0, null, Span: new(_regions.Count - 1, Smt.Const(0, 64), len, stride));
    }

    // ------------------------------------------------------------ lists

    const string ReadOnlyList = "System.Collections.Generic.IReadOnlyList`1";
    const string ListInterface = "System.Collections.Generic.IList`1";
    const string CollectionInterface = "System.Collections.Generic.ICollection`1";
    const string ReadOnlyCount = "System.Collections.Generic.IReadOnlyCollection`1";
    const string ReadOnlyWrapper = "System.Collections.ObjectModel.ReadOnlyCollection`1";
    const string ListPrefix = "System.Collections.Generic.List`1<";
    // .NET's longest array: a list can't grow past it (Array.MaxLength).
    static readonly ulong MaxArrayLength = (ulong)Array.MaxLength;

    // A List<T> of numbers: T; null for any other type.
    string? ListElem(string type)
    {
        if (!type.StartsWith(ListPrefix, StringComparison.Ordinal) || !type.EndsWith('>')) return null;
        string element = type[ListPrefix.Length..^1];
        CheckElementName(element);
        if (SharedOf(element) != null) return element;
        return TrySlotOf(element) is { Kind: 's' } slot && !element.EndsWith('*')
            && (IsStruct(slot) ? PackedStruct(element) : slot.Bits <= 64) ? element : null;
    }

    // ICollection<T>.CopyTo can retain the array supplied by the list
    // constructor. A shallow copy of a list can also share its storage.
    // Check after execution so an array first reached in a field later
    // in the method counts too. Count and Clear need no element access.
    readonly HashSet<(int Region, int Bytes, bool Write)> _listStorage = new();
    void AccessListStorage(int region, int bytes, string member)
    {
        // A span may view a list reached indirectly, e.g. via a union.
        // A byte view need not have the same element width.
        if (_spansOverArrays)
            throw new Unsupported("a span may share a list's backing array");
        // Enums and signed/unsigned views can have different names for
        // the same underlying array. Use element width conservatively.
        bool write = member is "Add" or "set_Item" or "Insert" or "RemoveAt" or "Remove";
        // Alternative paths through a single Add can reach different
        // regions. They cannot observe one another without a read.
        bool Standard(int r) => _standardLists.ContainsKey(r);
        if (_listStorage.Any(a => a.Region != region && a.Bytes == bytes && a.Write != write && (Standard(region) || Standard(a.Region))))
            AssumeSeparateCollections();
        if (_listStorage.Any(a => a.Region != region && a.Bytes == bytes && a.Write != write && !Standard(region) && !Standard(a.Region)))
            throw new Unsupported("a list may share its backing array with another list");
        _listStorage.Add((region, bytes, write));
    }

    // Keep string and record builders out of the numeric list layout
    // used for fields, arbitrary inputs and aliasing.
    string? BuilderElement(string element)
    {
        if (RecordBuilderElement(element)) return element;
        if (element != "String") return ListElem(ListPrefix + element + ">");
        CheckElementName(element);
        return element;
    }

    static int ListElementBytes(Slot element) => element.Kind switch
    {
        't' => StringIdBytes,
        'r' => sizeof(int),
        _ => element.Bits / 8
    };

    int ListStorageBytes(Slot element) =>
        StorageLayout.SequenceStride(nativeWidth, element.Kind, ScalarStorageBytes(element));

    static Layout ListLayout(string type) => new(type, 4, false, [("Count", 0, new Slot(32, 32, true))]);

    // A new empty list (new List<T>(), new List<T>(capacity)).
    Val NewList(State st, string elem, Val? capacity, Frame f, int pc)
    {
        if (capacity is not null)
        {
            NumericGuard(st, _s.Compare("bvsge", capacity, Smt.Const(0, capacity.Width)),
                "makes a list of negative capacity", f, pc);
            NumericGuard(st, _s.Compare("bvule", capacity, Smt.Const(MaxArrayLength, capacity.Width)),
                "makes a list with capacity above Array.MaxLength", f, pc);
            int stride = ListStorageBytes(SlotOf(elem));
            CheckPayload(st, capacity, stride, f.Method, pc);
            // The list owns this backing array. Supported operations may
            // grow it but never shrink it below the requested capacity.
            StartArray(st, _regions.Count, capacity, stride);
        }
        if (elem == "String") return NewStrings(st, null, ZeroMem());
        string type = ListPrefix + elem + ">";
        Layout l = RecordBuilderElement(elem) ? ListLayout(type) : LayoutOf(type);
        if (_listCases == null && HasSymbolicAssumption && _s.LiteralTests.Count != 0 &&
            _machine == null && _concurrent == null && _indices.Count == 0 && IsStruct(SlotOf(elem)))
            _listCases = new(_regions.Count, ZeroMem(), _s.LiteralTests);
        _regions.Add(new($"new List<{TypeShort(elem)}> at {Where(f.Method, pc)}", Smt.Const((ulong)l.Size, 64), IsObject: true, Logical: true, Fields: l, Exact: true));
        st.Mem = st.Mem.SetItem(_regions.Count - 1, ZeroMem());
        return new("object", 0, null, Ref: new(_regions.Count - 1, Smt.Const(0, 64)));
    }

    static bool ListViewGetter(Callee c) => c.HasThis && c.TypeArgs is [_] &&
        c.Key is ListInterface + "::get_Item(Int32)!0" or CollectionInterface + "::get_Count()Int32"
            or ReadOnlyList + "::get_Item(Int32)!0" or ReadOnlyCount + "::get_Count()Int32" || c.HasThis && c.TypeArgs is [_] && ListViewTest(c.Key);

    bool ConcreteListRead(Callee callee)
    {
        // Only the framework's nonvirtual getters. Interface dispatch
        // may invoke user code, and ListMember still checks each access.
        if (!callee.HasThis || callee.TypeArgs is not [var element] ||
            callee.Key is not ("System.Collections.Generic.List`1::get_Item(Int32)!0"
                or "System.Collections.Generic.List`1::get_Count()Int32"))
            return false;
        if (BuilderElement(element) == null)
        {
            NeedSharedList(element);
            return false;
        }
        RequireFrameworkMember(callee);
        return true;
    }

    SpanV ListElements(State st, int region, int bytes, string member, int storageBytes)
    {
        if (_inInvariant > 0) throw new Unsupported("reading a list in an object invariant");
        RequireCurrentKeys(st, region);
        if (_regions[region].PreExisting && member is not ("get_Count" or "Clear"))
            AccessListStorage(region, bytes, member);
        Val count = _listCases?.Count(region, st.Mem) ?? LoadMem(st.Mem, new(region, Smt.Const(0, 64)), 4);
        // An existing list already has a backing array large enough for Count.
        ulong limit = MaxElements(MaxArrayLength, storageBytes);
        st.Path = _s.And(st.Path, _s.And(_s.Compare("bvsge", count, Smt.Const(0, 32)),
            _s.Compare("bvule", count, Smt.Const(limit, 32))));
        return new(region, Smt.Const(ListHeader(region), 64), count, bytes);
    }

    // Addresses start at a multiple of their size, like in an array.
    ulong ListHeader(int region) => SharedListOf(_regions[region].Fields?.Type) != null ? (ulong)AddressBytes : 4;

    // The elements follow Count in the model. AccessListStorage guards
    // against aliases to the backing array that this layout cannot express.
    bool ListMember(Callee callee, string[] typeArgs, State st, Frame f, int pc, out bool dies)
    {
        dies = false;
        bool view = ListViewMember(callee.Key);
        if ((!view && !callee.Key.StartsWith("System.Collections.Generic.List`1::", StringComparison.Ordinal))
            || typeArgs.Length != 1 || !callee.HasThis)
            return false;
        bool rows = view && typeArgs[0].StartsWith(ListInterface + "<", StringComparison.Ordinal);
        // Count reads just the list header. No representation of the
        // element or assumption about its nullness is needed.
        bool countOnly = callee.Key is "System.Collections.Generic.List`1::get_Count()Int32" or CollectionInterface + "::get_IsReadOnly()Boolean";
        if (callee.Key == GetListEnumerator) return false;
        if (!countOnly && !rows && BuilderElement(typeArgs[0]) == null)
        {
            NeedSharedList(typeArgs[0]);
            return false;
        }
        string elemType = typeArgs[0];
        RequireFrameworkMember(callee);
        var stack = st.Stack;
        MethodRef method = f.Method;
        string key = callee.Key;
        string name = key[(key.IndexOf("::", StringComparison.Ordinal) + 2)..key.IndexOf('(')];
        var pts = callee.Sig.ParameterTypes;
        bool strings = elemType == "String";
        Val self = stack[stack.Count - pts.Length - 1];
        if (view)
        {
            // AsReadOnly wraps the owner. Interface dispatch on a subclass
            // can instead run user code, so require an exact List<T>.
            if (self is { Smt: "read-only list", Items: { } owner }) self = owner.Peek();
            else if (key.StartsWith(ReadOnlyWrapper, StringComparison.Ordinal)) return false;
            if (WholeArray(self) is int array)
            {
                if (strings || _regions[array].ArrayOf != ArrayElem(elemType)) return false;
            }
            else if (strings && self.Strings is { Length: null } texts)
            {
                if (!_regions[texts.Region].Exact && !_standardLists.ContainsKey(texts.Region))
                {
                    if (_indices.Count != 0 || key.StartsWith(ReadOnlyWrapper, StringComparison.Ordinal)) return false;
                    AssumeStandardCollection(method);
                }
            }
            else if (self.Ref is not { Offset.K: 0 } at || _regions[at.Mem].Fields?.Type != ListPrefix + elemType + ">") return false;
            // A class derived from List<T> could implement the interface again.
            else if (!ExactCollection(st, at.Mem))
            {
                if (_indices.Count != 0 || key.StartsWith(ReadOnlyWrapper, StringComparison.Ordinal)) return false;
                AssumeStandardCollection(method);
            }
        }
        if (strings && name is not ("get_IsReadOnly" or "get_Count" or "get_Item" or "set_Item" or "Add" or "Clear" or "ToArray"))
            throw new Unsupported($"List<string>.{name}");
        Slot es = rows ? LocalSlot(elemType) : countOnly && !strings && ListElem(ListPrefix + elemType + ">") == null
            ? ScalarSlot("Byte") : SlotOf(elemType);
        var shared = SharedOf(elemType);
        bool records = es.Kind == 'r' && shared == null;
        if (shared != null && name is not ("get_IsReadOnly" or "get_Count" or "get_Item" or "set_Item" or "Add" or "Insert" or "RemoveAt" or "Clear")
            && !(name is "Contains" or "IndexOf" or "Remove" && ReferenceEquality(elemType)))
            throw new Unsupported($"List<{TypeShort(elemType)}>.{name}");
        // A search would need the element type's own equality.
        if ((records || IsStruct(es)) && (view || name is not ("get_Count" or "get_Item" or "set_Item" or "Add" or "Insert" or "RemoveAt" or "Clear")))
            throw new Unsupported($"List<{TypeShort(elemType)}>.{name}");
        if (IsStruct(es) && _structReceiver is { } receiver && (elemType == receiver || Holds(LayoutOf(elemType), receiver)))
            throw new Unsupported("the struct receiver may be an element of a list");
        int e = rows ? RowIdBytes : shared != null ? AddressBytes : ListElementBytes(es);
        var args = new Val[pts.Length];
        for (int i = args.Length - 1; i >= 0; i--) { args[i] = stack[^1]; stack.RemoveAt(stack.Count - 1); }
        stack.RemoveAt(stack.Count - 1);
        Cond isNull = Smt.NullOf(self);
        if (self.IsNullLiteral || self.Ref is { } nr && nr.Mem == EmptyRegion())
            isNull = Cond.True;
        if (isNull.K != false)
        {
            Oblige(st, _s.Not(isNull), $"calls List.{name} on null", method, pc);
            // (Always null: the path ends there, Oblige reported it.)
            if (isNull.K == true)
                return dies = true;
            st.Path = _s.And(st.Path, _s.Not(isNull));
        }
        if (view && self.Span is { } arrayView)
        {
            Val length = ReadArrayLength(st, self, f, pc);
            if (name == "get_Count") stack.Add(length);
            else if (name == "get_IsReadOnly") stack.Add(Smt.Const(1, 32));
            else if (name != "set_Item" && ListViewChange(key))
            {
                NumericGuard(st, Cond.False, "changes the length of an array", f, pc, "System.NotSupportedException");
                return dies = true;
            }
            else if (name is not ("get_Item" or "set_Item")) return Unmodelled();
            else
            {
                NumericGuard(st, _s.Compare("bvult", args[0], length),
                    key.StartsWith(ListInterface, StringComparison.Ordinal)
                        ? "indexes an array through IList out of range"
                        : "indexes an array through IReadOnlyList out of range", f, pc, "System.ArgumentOutOfRangeException");
                if (st.Path.K == false) return dies = true;
                Val offset = _s.Binary("bvmul", _s.Resize(args[0], 64, false), Smt.Const((ulong)e, 64));
                var at = new RefV(arrayView.Mem, offset);
                if (name == "set_Item")
                {
                    if (rows) return Unmodelled();
                    if (shared != null) StoreSharedElement(shared, st, at, args[1], f, pc);
                    else Store(st, at, args[1], es.Bits / 8, f, pc, es);
                    return true;
                }
                stack.Add(rows ? ListRow(st, at, f, pc) : shared != null ? ReadSharedElement(shared, st.Mem, at) : Load(st, at, es, f, pc));
            }
            return true;
        }
        int k;
        if (strings && self.Strings is { Length: null } list)
            k = list.Region;
        else if (!strings && self.Ref is { } at && at.Offset.K == 0 && _regions[at.Mem].IsObject)
            k = at.Mem;
        else
            throw new Unsupported($"List.{name} on something not a list");
        if (!strings && _regions[k].Fields is { Size: 0 })
        {
            NeedSharedList(elemType);
            throw new Unsupported("an opaque list field");
        }
        if (records && !FreshRecordBuilder(k, elemType))
            throw new Unsupported("an external list of records");
        UseArray(st, k, method, pc);
        if (key == "System.Collections.Generic.List`1::AsReadOnly()System.Collections.ObjectModel.ReadOnlyCollection`1<!0>")
        {
            if (_regions[k].Fields?.Type != ListPrefix + elemType + ">" || !ExactCollection(st, k))
                throw new Unsupported("AsReadOnly requires an exact List<T>");
            if (Allocates(st, "calls " + Short(key), f, pc)) return dies = true;
            stack.Add(new("read-only list", 0, null) { Items = ImmutableStack<Val>.Empty.Push(self) });
            return true;
        }
        // String and object IDs use four logical bytes per reference.
        // Allocation checks use the target pointer size.
        int storageBytes = ListStorageBytes(es);
        SpanV items = ListElements(st, k, e, name, storageBytes);
        Val count = items.Length;
        if (name is "Add" or "Insert")
            CheckPayload(st, _s.Binary("bvadd", count, Smt.Const(1, 32)), storageBytes, method, pc);
        // Capacity isn't modelled, so either operation may grow the backing array.
        if (f.NoAlloc && name is "Add" or "Insert")
            Allocates(st, "calls " + Short(key), f, pc);
        RefV ItemAt(Val i) => new(k, _s.Binary("bvadd", items.Start, _s.Binary("bvmul", _s.Resize(i, 64, false), Smt.Const((ulong)e, 64))));
        // StoreMem prepares numeric values for extraction, including narrow list elements.
        Val Elem(Val v) => strings ? SequenceStringId(v, st, f)
            : shared != null ? SharedAddress(shared, v)
            : records ? ObjectId(v) ?? throw new Unsupported("an unresolved record in a list") : v;
        void Check(Cond ok, string what)
        {
            Oblige(st, ok, what, method, pc);
            st.Path = _s.And(st.Path, ok);
        }
        if (name == "get_IsReadOnly")
        {
            stack.Add(_s.FromCond(CollectionReadOnly(k)));
            return true;
        }
        var input = _standardLists.GetValueOrDefault(k);
        Val ItemValue(Val i) => shared != null ? SharedElement(shared, LoadItem(st.Mem, ItemAt(i), i, e)).Ref!.Offset
            : _s.Resize(ReadScalar(LoadItem(st.Mem, ItemAt(i), i, e), es), 64, false);
        if (!strings && !records && !IsStruct(es) && es.Number == NumberKind.Bits || shared != null)
            UseDistinctItems(st, f, k, count, ItemValue);
        // IList<T> and the others share this storage. Only the calls made
        // through an interface can meet a read-only collection.
        if (view && input != null && ListViewChange(key))
        {
            NumericGuard(st, _s.Not(name == "set_Item" ? input.Fixed : input.ReadOnly), ReadOnlyChange, f, pc, "System.NotSupportedException");
            if (st.Path.K == false) return dies = true;
        }
        // Changing the list moves the items that were read before.
        void NoteMoved(int by)
        {
            if (input == null && shared == null) return;
            foreach (string i in _s.ArrayIndices.TakeLast(4).Distinct().ToList())
                _s.ArrayIndices.Add(_s.Binary("bvadd", new(i, 32, null), Smt.Const((uint)by, 32)).Smt);
        }
        bool comparable = shared != null ? ReferenceEquality(elemType) : !strings && !records && es.Number == NumberKind.Bits && !IsStruct(es);
        // The new memory has no null element if the old one had none.
        string before = MemoryVersion(st.Mem, k);
        bool present = shared != null && (_presentLists.Contains(before) || before == ZeroMem()) &&
            (name is not ("Add" or "Insert" or "set_Item") || Smt.NullOf(args[^1]).K == false);
        // What the change does to the items, by index i.
        string? held = ListItems(st.Mem, k, e);
        void Rebuild(Func<string, string> items)
        {
            if (held == null) return;
            held = _s.ItemFn(8 * e, items(held));
            _s.ItemFunctions = true;
        }
        string Stored(Val v) => _s.Resize(Elem(v), 8 * e, false).Smt;
        void Present()
        {
            if (held != null) _listItems[(MemoryVersion(st.Mem, k), e)] = held;
            if (present) _presentLists.Add(MemoryVersion(st.Mem, k));
        }
        void SetCount(Val n)
        {
            CheckWrite(st, k, Smt.Const(0, 64), Smt.Const(4, 64), method, pc);
            st.Mem = StoreMem(st.Mem, k, Smt.Const(0, 64), n, 4);
            _listCases?.Remember(k, st.Mem, n);
            Present();
            StaleIterators(st, k);
        }
        switch (name)
        {
            case "get_Count":
                stack.Add(count);
                return true;
            case "get_Item" when args.Length == 1:
                Check(_s.Compare("bvult", args[0], count), "indexes a list out of range");
                if (shared != null)
                {
                    SharedListRead(args[0]);
                    stack.Add(SharedElement(shared, LoadItem(st.Mem, ItemAt(args[0]), args[0], e)));
                    return true;
                }
                Val item = LoadItem(st.Mem, ItemAt(args[0]), args[0], e);
                stack.Add(records ? BuilderRecord(item, elemType) : strings ? StringOf(item) : ReadScalar(item, es));
                return true;
            case "set_Item" when args.Length == 2:
                Check(_s.Compare("bvult", args[0], count), "indexes a list out of range");
                CheckWrite(st, k, ItemAt(args[0]).Offset, ItemAt(_s.Binary("bvadd", args[0], Smt.Const(1, 32))).Offset, method, pc);
                st.Mem = StoreMem(st.Mem, k, ItemAt(args[0]).Offset, Elem(args[1]), e);
                Rebuild(old => $"(ite (= i {args[0].Smt}) {Stored(args[1])} ({old} i))");
                Present();
                StaleIterators(st, k);
                return true;
            case "Add" when args.Length == 1 && input is { Keeps: false }:
            {
                // A set ignores an item it holds already, and can put a new
                // one anywhere.
                Cond known = input.Rejects;
                if (known.K != false)
                {
                    if (comparable)
                        known = _s.And(known, _s.Not(_s.Compare("=", IndexOfIn(st, items, shared != null ? SharedAddress(shared, args[0]) : _s.Resize(args[0], 8 * e, false), f), Smt.Const(0xFFFFFFFF, 32))));
                    else
                    {
                        RequireExactWitness("equality");
                        known = _s.And(known, _s.FreshBool($"held{_havocs++}"));
                    }
                }
                Check(_s.Or(known, _s.Compare("bvult", count, Smt.Const(MaxArrayLength, 32))), "grows a list past .NET's longest array");
                if (_regions[k].PreExisting) CheckInputGrowth(st, count, storageBytes, method, pc);
                NoteMoved(1);
                Val place = _s.Fresh($"place_at{_havocs++}", 32);
                _s.ArrayIndices.Add(place.Smt);
                _s.NoteAccess(place.Smt);
                st.Path = _s.And(st.Path, _s.And(_s.Compare("bvule", place, count), _s.Or(_s.Not(known), _s.Compare("=", place, count))));
                string prev = st.Mem.TryGetValue(k, out string? pm) ? pm : Initial(k);
                Val from = ItemAt(place).Offset;
                WriteSpan(st, items with { Start = _s.Binary("bvadd", from, Smt.Const((ulong)e, 64)), Length = _s.Binary("bvsub", count, place) }, method, pc,
                    rel => $"({prev} (bvadd {from.Smt} {rel}))");
                st.Mem = StoreMem(st.Mem, k, from, Elem(args[0]), e);
                Rebuild(old => Inserted(old, place.Smt, Stored(args[0])));
                SetCount(_s.Ite(known, count, _s.Binary("bvadd", count, Smt.Const(1, 32))));
                if (pts.Length == 1 && callee.Sig.ReturnType == "Boolean") stack.Add(_s.FromCond(_s.Not(known)));
                return true;
            }
            case "Add" when args.Length == 1:
                Check(_s.Compare("bvult", count, Smt.Const(MaxArrayLength, 32)), "grows a list past .NET's longest array");
                if (_regions[k].PreExisting) CheckInputGrowth(st, count, storageBytes, method, pc);
                st.Mem = StoreMem(st.Mem, k, ItemAt(count).Offset, Elem(args[0]), e);
                Rebuild(old => $"(ite (= i {count.Smt}) {Stored(args[0])} ({old} i))");
                SetCount(_s.Binary("bvadd", count, Smt.Const(1, 32)));
                return true;
            case "Insert" when args.Length == 2:
            {
                Check(_s.Compare("bvule", args[0], count), "inserts into a list out of range");
                Check(_s.Compare("bvult", count, Smt.Const(MaxArrayLength, 32)), "grows a list past .NET's longest array");
                if (_regions[k].PreExisting) CheckInputGrowth(st, count, storageBytes, method, pc);
                // Elements from the index on move up one.
                string prev = st.Mem.TryGetValue(k, out string? pm) ? pm : Initial(k);
                Val from = ItemAt(args[0]).Offset;
                WriteSpan(st, items with { Start = _s.Binary("bvadd", from, Smt.Const((ulong)e, 64)), Length = _s.Binary("bvsub", count, args[0]) }, method, pc,
                    rel => $"({prev} (bvadd {from.Smt} {rel}))");
                st.Mem = StoreMem(st.Mem, k, from, Elem(args[1]), e);
                Rebuild(old => Inserted(old, args[0].Smt, Stored(args[1])));
                SetCount(_s.Binary("bvadd", count, Smt.Const(1, 32)));
                return true;
            }
            case "Remove" when args.Length == 1 && comparable:
            {
                Val gone = shared != null ? SharedAddress(shared, args[0]) : _s.Resize(args[0], 8 * e, false);
                Val r = IndexOfIn(st, items, gone, f);
                NoteMoved(-1);
                Cond found = _s.Not(_s.Compare("=", r, Smt.Const(0xFFFFFFFF, 32)));
                string prev = st.Mem.TryGetValue(k, out string? pm) ? pm : Initial(k);
                Val from = ItemAt(r).Offset;
                Val after = _s.Ite(found, _s.Binary("bvsub", _s.Binary("bvsub", count, r), Smt.Const(1, 32)), Smt.Const(0, 32));
                WriteSpan(st, items with { Start = from, Length = after }, method, pc,
                    rel => $"({prev} (bvadd (bvadd {from.Smt} (_ bv{e} 64)) {rel}))");
                Rebuild(old => $"({old} (ite (bvult i {r.Smt}) i (bvadd i (_ bv1 32))))");
                SetCount(_s.Ite(found, _s.Binary("bvsub", count, Smt.Const(1, 32)), count));
                // A set held it only once.
                if (input is { Set: true } && _indices.Count == 0)
                    st.Path = _s.And(st.Path, Quantify(ZeroIndex, LoadMem(st.Mem, new(k, Smt.Const(0, 64)), 4), st, f, false, false, (i, _) =>
                    {
                        _predicateIndices.Add(i.Smt);
                        return _s.Not(_s.Compare("=", ElementOf(st, items, i), gone));
                    }));
                stack.Add(_s.FromCond(found));
                return true;
            }
            case "RemoveAt" when args.Length == 1:
            {
                Check(_s.Compare("bvult", args[0], count), "removes from a list out of range");
                // Elements after the index move down one.
                string prev = st.Mem.TryGetValue(k, out string? pm) ? pm : Initial(k);
                Val from = ItemAt(args[0]).Offset;
                Val after = _s.Binary("bvsub", _s.Binary("bvsub", count, args[0]), Smt.Const(1, 32));
                WriteSpan(st, items with { Start = from, Length = after }, method, pc,
                    rel => $"({prev} (bvadd (bvadd {from.Smt} (_ bv{e} 64)) {rel}))");
                Rebuild(old => $"({old} (ite (bvult i {args[0].Smt}) i (bvadd i (_ bv1 32))))");
                SetCount(_s.Binary("bvsub", count, Smt.Const(1, 32)));
                return true;
            }
            case "Clear" when args.Length == 0:
                SetCount(Smt.Const(0, 32));
                return true;
            case "Contains" or "IndexOf" when args.Length == 1 && (shared != null || es.Number == NumberKind.Bits):
            {
                Val r = IndexOfIn(st, items, shared != null ? SharedAddress(shared, args[0]) : _s.Resize(args[0], 8 * e, false), f);
                stack.Add(name == "IndexOf" ? r : _s.FromCond(_s.Not(_s.Compare("=", r, Smt.Const(0xFFFFFFFF, 32)))));
                return true;
            }
            case "ToArray" when args.Length == 0:
                if (f.NoAlloc)
                    Allocates(st, "new array from ToArray", f, pc, _s.Not(_s.NonZero(count)));
                CheckPayload(st, count, storageBytes, method, pc);
                stack.Add(strings ? NewStrings(st, count, st.Mem[k]) : ArrayOfSpan(st, items, elemType));
                // The source is still live when the copy is allocated.
                UseArray(st, k, method, pc);
                return true;
        }
        return Unmodelled();

        static string Inserted(string old, string at, string item) =>
            $"(ite (bvult i {at}) ({old} i) (ite (= i {at}) {item} ({old} (bvsub i (_ bv1 32)))))";
        bool Unmodelled() => throw new Unsupported($"{OpenName(callee.Key[..callee.Key.IndexOf("::", StringComparison.Ordinal)])[(callee.Key.LastIndexOf('.', callee.Key.IndexOf('`')) + 1)..].Split('`')[0]}.{name}");
    }

    // ------------------------------------------------------------ spans

    // A span of no memory: default, Span<T>.Empty, one of a null array.
    // (Null: a ref from it is refused, see op_Implicit.)
    Val EmptySpan(int elem)
        => new("span", 0, null, Span: new(EmptyRegion(), Smt.Const(0, 64), Smt.Const(0, 32), elem), Null: Cond.True);

    // A span of an array, as new Span<T>(array[, start, length]) and
    // AsSpan make it: a null array gives an empty span (with a range
    // other than 0, 0 it throws), a range past its end throws.
    Val SpanOfArray(State st, Val arr, Val? start, Val? length, int elem, Frame f, int pc)
    {
        var method = f.Method;
        if (arr.IsNullLiteral)
        {
            if (start is not null)
            {
                Cond zero = _s.And(_s.Compare("=", start, Smt.Const(0, start.Width)), length is null ? Cond.True : _s.Compare("=", length, Smt.Const(0, length.Width)));
                Oblige(st, zero, "makes a span out of range", method, pc);
                st.Path = _s.And(st.Path, zero);
            }
            return EmptySpan(elem);
        }
        if (arr.Span is not { } a || a.ElemBytes != elem)
            throw new Unsupported("a span of something not an array");
        Cond isNull = Smt.NullOf(arr);
        if (arr.Smt == "array") ReadArrayLength(st, arr, f, pc, isNull);
        Val from = start ?? Smt.Const(0, 32);
        // Keep the length expression of a full view so that counts of the
        // span and counts inferred on its source share a memory snapshot.
        Val len = length ?? (from.K == 0 ? a.Length : _s.Binary("bvsub", a.Length, from));
        if (start is not null)
        {
            // As .NET: (uint)start <= Length, (uint)length <= Length - start.
            Cond ok = _s.Compare("bvule", from, a.Length);
            if (length is not null)
                ok = _s.And(ok, _s.Compare("bvule", length, _s.Binary("bvsub", a.Length, from)));
            Cond onNull = _s.And(_s.Compare("=", from, Smt.Const(0, 32)), length is null ? Cond.True : _s.Compare("=", length, Smt.Const(0, 32)));
            Cond fine = _s.Or(_s.And(isNull, onNull), _s.And(_s.Not(isNull), ok));
            Oblige(st, fine, "makes a span out of range", method, pc);
            st.Path = _s.And(st.Path, fine);
        }
        Val startBytes = _s.Binary("bvadd", a.Start, _s.Binary("bvmul", _s.Resize(from, 64, false), Smt.Const((ulong)elem, 64)));
        if (isNull.K != false)
            return new("span", 0, null, Span: new(a.Mem, _s.Ite(isNull, a.Start, startBytes), _s.Ite(isNull, Smt.Const(0, 32), len), elem), Null: isNull);
        var slice = new SpanV(a.Mem, startBytes, len, elem);
        if (elem == 4 && from.K != 0 && WholeArray(arr) is int region && _regions[region].ArrayOf == "UInt32")
            _arraySlices[slice] = (a, from);
        return new("span", 0, null, Span: slice);
    }

    // The byte at `rel` (bytes from a span's start) of a value repeated
    // element after element: its bytes, low first.
    static string ByteOfElement(List<string> bytes, string rel)
    {
        if (bytes.Count == 1)
            return bytes[0];
        string body = bytes[^1];
        for (int i = bytes.Count - 2; i >= 0; i--)
            body = $"(ite (= (bvurem {rel} (_ bv{bytes.Count} 64)) (_ bv{i} 64)) {bytes[i]} {body})";
        return body;
    }

    // Writes every byte of a span: byteAt gets its offset from the span's
    // start (SMT, 64 bits) and gives the byte.
    void WriteSpan(State st, SpanV sp, MethodRef method, int pc, Func<string, string> byteAt, Cond? when = null, Val? sameRegionSource = null)
    {
        if (sp.Length.K == 0)
            return;
        UseSpan(st, sp, method, pc, when);
        if (_constantMem.ContainsKey(sp.Mem))
            throw new Unsupported("writing memory no one writes (a string's, a literal's)");
        string prev = st.Mem.TryGetValue(sp.Mem, out string? m) ? m : Initial(sp.Mem);
        Val bytes = _s.Binary("bvmul", _s.Resize(sp.Length, 64, false), Smt.Const((ulong)sp.ElemBytes, 64));
        if (_frames.Count != 0)
        {
            // TryCopyTo leaves its destination untouched when it fails.
            var write = when is null ? st : new State { Stack = [], Path = _s.And(st.Path, when) };
            CheckWrite(write, sp.Mem, sp.Start, _s.Binary("bvadd", sp.Start, bytes), method, pc);
        }
        // A self-copy may still write outside a frame, but it cannot
        // change the bytes. Check the write above before reusing memory.
        Cond self = sameRegionSource is null ? Cond.False : _s.Compare("=", sp.Start, sameRegionSource);
        if (self.K == true)
            return;
        string rel = $"(bvsub a {sp.Start.Smt})";
        string inside = $"(and (bvuge a {sp.Start.Smt}) (bvult {rel} {bytes.Smt}){(when is null || when.K == true ? "" : " " + when.Smt)})";
        string next = _s.MemFn($"(ite {inside} {byteAt(rel)} ({prev} a))");
        st.Mem = st.Mem.SetItem(sp.Mem, next);
        if (_countedByte is not null)
        {
            Cond unchanged = _s.Or(self, _s.Compare("=", bytes, Smt.Const(0, 64)));
            if (when is not null)
                unchanged = _s.Or(unchanged, _s.Not(when));
            if (unchanged.K != false)
                _counts[(sp.Mem, next)] = _s.Ite(unchanged, ByteCount(sp.Mem, prev), ByteCount(sp.Mem, next));
        }
    }

    // Copies a span's elements to the start of another, as memmove does
    // (read from both as they were), when `when` holds.
    void CopySpan(State st, SpanV from, SpanV to, Cond when, MethodRef method, int pc)
    {
        if (from.ElemBytes != to.ElemBytes)
            throw new Unsupported("copying between spans of different elements");
        if (when.K == false)
            return;
        UseSpan(st, from, method, pc, when);
        string src = st.Mem.TryGetValue(from.Mem, out string? m) ? m : Initial(from.Mem);
        string? prior = _copyDestinations.Contains(to.Mem) && when.K == true && _stringMem.Contains(from.Mem)
            ? MemoryVersion(st.Mem, to.Mem) : null;
        WriteSpan(st, to with { Length = from.Length }, method, pc, rel => $"({src} (bvadd {from.Start.Smt} {rel}))", when,
            sameRegionSource: from.Mem == to.Mem ? from.Start : null);
        if (prior != null && MemoryVersion(st.Mem, to.Mem) is var next && next != prior)
            _textCopies[next] = new(prior, from, to);
    }

    // A new array holding a span's elements (ToArray).
    Val ArrayOfSpan(State st, SpanV sp, string elemType)
    {
        CheckElementName(elemType);
        Slot e = SlotOf(elemType);
        if (!StorageLayout.ArrayCopyElement(e.Kind == 's', e.Kind == 's' && IsStruct(e), e.Bits, sp.ElemBytes))
            throw new Unsupported("an array of something not a number");
        Val len = sp.Length;
        string src = st.Mem.TryGetValue(sp.Mem, out string? m) ? m : Initial(sp.Mem);
        Val size = ScaledBytes(len, sp.ElemBytes);
        StartArray(st, _regions.Count, len, ScalarStorageBytes(e));
        _regions.Add(new("an array copied from a span", size, Logical: e.Number == NumberKind.Decimal || FrameworkTime(e.Type), ArrayOf: ArrayElem(elemType), ArrayLen: len, ElemBytes: sp.ElemBytes,
            SharedEmpty: len.K is null or 0));
        st.Mem = st.Mem.SetItem(_regions.Count - 1, _s.MemFn($"(ite (bvult a {size.Smt}) ({src} (bvadd {sp.Start.Smt} a)) (_ bv0 8))"));
        return new("array", 0, null, Span: new(_regions.Count - 1, Smt.Const(0, 64), len, sp.ElemBytes));
    }

    // An element of a span, its index known in range.
    Val ElementOf(State st, SpanV sp, Val index)
    {
        var at = new RefV(sp.Mem, _s.Binary("bvadd", sp.Start, _s.Binary("bvmul", _s.Resize(index, 64, false), Smt.Const((ulong)sp.ElemBytes, 64))));
        // Only a list's own items start at the index zero of its function.
        return _listItems.Count != 0 && _regions[sp.Mem].Fields?.Type?.StartsWith(ListPrefix, StringComparison.Ordinal) == true && sp.Start.K == ListHeader(sp.Mem)
            ? LoadItem(st.Mem, at, index, sp.ElemBytes) : LoadMem(st.Mem, at, sp.ElemBytes);
    }

    // Do two spans hold the same elements (bit for bit)? Element by
    // element when either's length is known and at most 64; otherwise
    // a Boolean of its own: equal ones have equal lengths, unequal ones
    // of one length differ at an index of their own.
    int _sameSpans;
    Cond SameElements(State st, SpanV x, SpanV y, MethodRef method, int pc)
    {
        Cond sameLen = _s.Compare("=", x.Length, y.Length);
        UseSpan(st, x, method, pc, sameLen);
        UseSpan(st, y, method, pc, sameLen);
        if ((x.Length.K ?? y.Length.K) is ulong n && n <= 64)
        {
            Cond all = sameLen;
            for (ulong k = 0; k < n && all.K != false; k++)
                all = _s.And(all, _s.Compare("=", ElementOf(st, x, Smt.Const(k, 32)), ElementOf(st, y, Smt.Const(k, 32))));
            return all;
        }
        RequireExactWitness("SequenceEqual");
        int no = _sameSpans++;
        Cond same = _s.FreshBool($"same_span{no}");
        Val w = _s.Fresh($"span_diff{no}", 32);
        _s.Defs.Append($"(assert (=> {same.Smt} {sameLen.Smt}))\n");
        Cond differs = _s.And(_s.Compare("bvult", w, x.Length), _s.Not(_s.Compare("=", ElementOf(st, x, w), ElementOf(st, y, w))));
        string witness = $"(=> (and (not {same.Smt}) {sameLen.Smt}) {differs.Smt})";
        _s.Defs.Append($"(assert {witness})\n");
        return same;
    }

    // The first index of a span holding v, or -1: exactly when its length
    // is known and at most 64; otherwise -1 or an index in range holding
    // it (which one, and that -1 means none holds it, isn't said).
    readonly Dictionary<(string, string, string, string), (Val Index, Cond Holds)> _searches = [];

    Val IndexOfIn(State st, SpanV x, Val v, Frame? f = null)
    {
        Val r;
        if (x.Length.K is ulong n && n <= 64)
        {
            r = Smt.Const(0xFFFFFFFF, 32);
            for (long k = (long)n - 1; k >= 0; k--)
                r = _s.Ite(_s.Compare("=", ElementOf(st, x, Smt.Const((ulong)k, 32)), v), Smt.Const((ulong)k, 32), r);
            return r;
        }
        RequireExactWitness("IndexOf");
        // Two searches of the same items have one answer.
        var search = (MemoryVersion(st.Mem, x.Mem), x.Start.Smt, x.Length.Smt, v.Smt);
        bool complete = f != null && _indices.Count == 0 && (_standardLists.ContainsKey(x.Mem) || _shared.Count != 0);
        if (complete && _searches.TryGetValue(search, out var before))
        {
            st.Path = _s.And(st.Path, before.Holds);
            return before.Index;
        }
        r = _s.Fresh($"index_of{_sameSpans++}", 32);
        Cond found = _s.And(_s.Compare("bvult", r, x.Length), _s.Compare("=", ElementOf(st, x, r), v));
        _s.Defs.Append($"(assert (or (= {r.Smt} #xffffffff) {found.Smt}))\n");
        // It is the first match. Say so at the elements a proof is most
        // likely to ask about: the ends and those already read.
        var ends = new[] { Smt.Const(0, 32).Smt, Smt.Const(1, 32).Smt, _s.Binary("bvsub", x.Length, Smt.Const(1, 32)).Smt };
        foreach (string i in ends.Concat(_s.ArrayIndices.TakeLast(Smt.MaxAccessIndices)).Distinct())
        {
            Val at = new(i, 32, null);
            Cond earlier = _s.And(_s.Compare("bvult", at, r), _s.Compare("bvult", at, x.Length));
            Cond same = _s.Compare("=", ElementOf(st, x, at), v);
            _s.Defs.Append($"(assert (or (not {earlier.Smt}) (not {same.Smt})))\n");
        }
        if (complete)
        {
            // No item before it matches, or none at all.
            Cond none = Quantify(ZeroIndex, x.Length, st, f!, false, false, (i, _) =>
            {
                _predicateIndices.Add(i.Smt);
                return _s.Or(_s.Not(_s.Compare("bvult", i, r)), _s.Not(_s.Compare("=", ElementOf(st, x, i), v)));
            });
            st.Path = _s.And(st.Path, none);
            _s.ArrayIndices.Add(r.Smt);
            _s.NoteAccess(r.Smt);
            _searches[search] = (r, none);
        }
        return r;
    }

    // Check the getter in the referenced runtime, independently of
    // the runtime hosting the prover.
    Instruction? ConstantLoad(MethodRef fn)
    {
        var md = fn.M.R.GetMethodDefinition(fn.H);
        if (md.RelativeVirtualAddress == 0) return null;
        var body = fn.M.Pe.GetMethodBody(md.RelativeVirtualAddress);
        return body.ExceptionRegions.Length == 0 &&
            Instructions(new Frame { Method = fn, Il = body.GetILReader() }, false) is [var load, { Code: ILOpCode.Ret }]
            && BodyEdit(fn, load.Pc) == null ? load : null;
    }

    // Framework models must not replace user code with the same name.
    void RequireFrameworkMember(Callee callee)
    {
        // A name-based lookup can find a CoreLib method even when an
        // unread assembly actually owns the referenced method.
        if (callee.LocalOwner is { } owner && owner == callee.Def?.M
            && owner.R.GetString(owner.R.GetAssemblyDefinition().Name) is "System.Private.CoreLib" or "mscorlib"
            && world.Types.TryGetValue("System.Object", out var root) && root?.M == owner)
            return;
        if (callee.ReferencedAssembly is "System.Collections" or "System.Runtime" or "System.Memory" or "System.Private.CoreLib" or "netstandard" or "mscorlib"
            && (callee.Def is null || world.Types.TryGetValue("System.Object", out var core) && core?.M == callee.Def.M))
            return;
        throw new Unsupported("an unrecognized implementation of " + Short(callee.Key));
    }

    // MemoryExtensions' members on spans of numbers, and Array.Copy.
    bool MemoryMember(Callee callee, string[] methodArgs, State st, Frame f, int pc)
    {
        var stack = st.Stack;
        string key = callee.Key;
        var pts = callee.Sig.ParameterTypes;
        string name = key[(key.IndexOf("::", StringComparison.Ordinal) + 2)..key.IndexOf('(')];
        Val[] PopN(int n) { var a = new Val[n]; for (int i = n - 1; i >= 0; i--) { a[i] = stack[^1]; stack.RemoveAt(stack.Count - 1); } return a; }
        bool IsSpan(string t) => t.StartsWith("System.Span`1", StringComparison.Ordinal) || t.StartsWith("System.ReadOnlySpan`1", StringComparison.Ordinal);
        if (key.StartsWith("System.Array::Copy(System.Array,System.Array,Int32)", StringComparison.Ordinal)
            || key.StartsWith("System.Array::Copy(System.Array,Int32,System.Array,Int32,Int32)", StringComparison.Ordinal))
        {
            var a = PopN(pts.Length);
            Val src = a[0], dst = a[pts.Length == 3 ? 1 : 2];
            Val si = pts.Length == 3 ? Smt.Const(0, 32) : a[1], di = pts.Length == 3 ? Smt.Const(0, 32) : a[3], n = a[^1];
            foreach (Val arr in new[] { src, dst })
            {
                Cond isNull = Smt.NullOf(arr);
                if (arr.IsNullLiteral || isNull.K != false)
                {
                    Oblige(st, _s.Not(isNull), "passes null to Array.Copy", f.Method, pc);
                    st.Path = _s.And(st.Path, _s.Not(isNull));
                    if (isNull.K == true) return true;
                }
            }
            if (src.Span is not { } s || dst.Span is not { } d || WholeArray(src) is not int rs || WholeArray(dst) is not int rd
                || _regions[rs].ArrayOf != _regions[rd].ArrayOf)
                throw new Unsupported("Array.Copy of arrays of different elements (or not arrays)");
            Cond ok = _s.And(_s.And(_s.Compare("bvsge", n, Smt.Const(0, 32)), _s.Compare("bvsge", si, Smt.Const(0, 32))), _s.Compare("bvsge", di, Smt.Const(0, 32)));
            Val n64 = _s.Resize(n, 64, true), si64 = _s.Resize(si, 64, true), di64 = _s.Resize(di, 64, true);
            ok = _s.And(ok, _s.And(_s.Compare("bvule", _s.Binary("bvadd", si64, n64), _s.Resize(s.Length, 64, false)),
                                   _s.Compare("bvule", _s.Binary("bvadd", di64, n64), _s.Resize(d.Length, 64, false))));
            Oblige(st, ok, "copies an array out of range", f.Method, pc);
            st.Path = _s.And(st.Path, ok);
            Val e = Smt.Const((ulong)s.ElemBytes, 64);
            CopySpan(st, new(s.Mem, _s.Binary("bvadd", s.Start, _s.Binary("bvmul", si64, e)), n, s.ElemBytes),
                         new(d.Mem, _s.Binary("bvadd", d.Start, _s.Binary("bvmul", di64, e)), n, d.ElemBytes), Cond.True, f.Method, pc);
            return true;
        }
        bool implicitText = key == "System.String::op_Implicit(String)System.ReadOnlySpan`1<Char>" && !UsesZeroCore();
        if (implicitText) RequireFrameworkMember(callee);
        else if (!key.StartsWith("System.MemoryExtensions::", StringComparison.Ordinal)) return false;
        // A string's chars (null: an empty span).
        if (implicitText || name == "AsSpan" && pts.Length is >= 1 and <= 3 && pts[0] == "String" && pts.Skip(1).All(t => t == "Int32"))
        {
            var a = PopN(pts.Length);
            Val str = a[0].IsNullLiteral ? a[0] : a[0] with { Span = a[0].Span is { } ss ? ss with { Id = null } : null };
            Val view = SpanOfArray(st, str, pts.Length > 1 ? a[1] : null, pts.Length > 2 ? a[2] : null, 2, f, pc);
            if (pts.Length > 1 && a[0].Span is { } text && Smt.NullOf(str).K == false && view.Span is { } slice)
                _textSlices[slice] = (text, a[1], pts.Length == 2);
            stack.Add(view);
            return true;
        }
        // (Generic over T: its size from the method's type argument.)
        if (methodArgs.Length != 1 || TrySlotOf(methodArgs[0]) is not { Kind: 's' } es || IsStruct(es))
            return false;
        int elem = es.Bits / 8;
        bool integral = es.Number == NumberKind.Bits;
        if (es.Number == NumberKind.Decimal && name is "SequenceEqual" or "StartsWith" or "IndexOf" or "Contains")
            throw new Unsupported(name + " on decimal spans");
        switch (name)
        {
            case "AsSpan" when pts.Length is >= 1 and <= 3 && pts[0].EndsWith("[]", StringComparison.Ordinal) && pts.Skip(1).All(t => t == "Int32"):
            {
                var a = PopN(pts.Length);
                stack.Add(SpanOfArray(st, a[0], pts.Length > 1 ? a[1] : null, pts.Length > 2 ? a[2] : null, elem, f, pc));
                return true;
            }
            case "CountAny" when key == ReadOnlySpanCountAny && methodArgs[0] == "Char":
            {
                var args = PopN(2);
                stack.Add(CountCharacters(st, args[0], args[1], f, pc));
                return true;
            }
            case "Count" when key is SpanCount or ReadOnlySpanCount && methodArgs[0] is "Char" or "Int32":
            {
                var args = PopN(2);
                if (args[0].Span is not { } source || source.ElemBytes != elem)
                    throw new Unsupported("Count requires a span with matching element type");
                stack.Add(CountSpan(st, source, args[1], f, pc));
                return true;
            }
            case "Reverse" when pts.Length == 1 && IsSpan(pts[0]):
            {
                SpanV x = PopN(1)[0].Span ?? throw new Unsupported("Reverse of something not a span");
                // Byte j of element i is byte j of element Length-1-i, as it was.
                string prev = st.Mem.TryGetValue(x.Mem, out string? m) ? m : Initial(x.Mem);
                string e = $"(_ bv{elem} 64)", last = _s.Binary("bvsub", _s.Resize(x.Length, 64, false), Smt.Const(1, 64)).Smt;
                WriteSpan(st, x, f.Method, pc, rel => $"({prev} (bvadd {x.Start.Smt} (bvadd (bvmul (bvsub {last} (bvudiv {rel} {e})) {e}) (bvurem {rel} {e}))))");
                // Reversing any subrange preserves the whole region's byte counts.
                if (_countedByte is not null && st.Mem.TryGetValue(x.Mem, out string? reversed))
                    _counts[(x.Mem, reversed)] = ByteCount(x.Mem, prev);
                return true;
            }
            case "SequenceEqual" when pts.Length == 2 && pts.All(IsSpan) && integral:
            {
                var a = PopN(2);
                SpanV x = a[0].Span ?? throw new Unsupported("SequenceEqual of something not a span");
                SpanV y = a[1].Span ?? throw new Unsupported("SequenceEqual of something not a span");
                stack.Add(_s.FromCond(SameElements(st, x, y, f.Method, pc)));
                return true;
            }
            case "StartsWith" when pts.Length == 2 && pts.All(IsSpan) && integral:
            {
                var a = PopN(2);
                SpanV x = a[0].Span ?? throw new Unsupported("StartsWith of something not a span"), y = a[1].Span ?? throw new Unsupported("StartsWith of something not a span");
                Cond fits = _s.Compare("bvule", y.Length, x.Length);
                // (The prefix read only where it fits: within x's memory.)
                stack.Add(_s.FromCond(_s.And(fits, SameElements(st, x with { Length = _s.Ite(fits, y.Length, x.Length) }, y, f.Method, pc))));
                return true;
            }
            case "IndexOfAny" or "IndexOfAnyExcept" or "LastIndexOf" or "LastIndexOfAny" or "LastIndexOfAnyExcept"
                when integral && PrimitiveRules.Integral(Primitive(methodArgs[0])) && !UsesZeroCore() &&
                    pts.Length is >= 2 and <= 4 && IsSpan(pts[0]) &&
                    (pts.Skip(1).All(t => t == "!!0") || pts.Length == 2 && IsSpan(pts[1]) && name != "LastIndexOf"):
            {
                var a = PopN(pts.Length);
                var source = a[0].Span ?? throw new Unsupported(name + " source");
                var set = IsSpan(pts[1]) ? a[1].Span ?? throw new Unsupported(name + " set") : null;
                stack.Add(SearchIndex(source, set, a[1..], name.StartsWith("Last", StringComparison.Ordinal),
                    name.EndsWith("Except", StringComparison.Ordinal), st, f, pc));
                return true;
            }
            case "IndexOf" or "Contains" when pts.Length == 2 && IsSpan(pts[0]) && !IsSpan(pts[1]) && integral:
            {
                var a = PopN(2);
                SpanV x = a[0].Span ?? throw new Unsupported(name + " of something not a span");
                UseSpan(st, x, f.Method, pc);
                Val r = IndexOfIn(st, x, _s.Resize(a[1], 8 * elem, false));
                stack.Add(name == "IndexOf" ? r : _s.FromCond(_s.Not(_s.Compare("=", r, Smt.Const(0xFFFFFFFF, 32)))));
                return true;
            }
        }
        return false;
    }

    // A field's array in a counterexample, by its id.
    string ArrayName(BigInteger id)
    {
        if (id.IsZero)
            return "null";
        for (int k = 0; k < _regions.Count; k++)
            if (_regions[k].ArrayOf is not null && IdOf(k).K == (ulong)id)
                return _regions[k].Name.StartsWith("in_", StringComparison.Ordinal) ? InputName(_regions[k].Name) : _regions[k].Name;
        return "an array not modelled";
    }

    static Val NullLiteral => new("null", 0, null);

    // A type's name without its namespace or the type it is nested in.
    static string TypeShort(string type) => type[(type.LastIndexOfAny(['.', '/']) + 1)..];

    // Objects of one type not made by the spec that a field can lead to: at
    // most this many; a path that needs another fails ("reaches more").
    int PoolLimit => world.ObjectLimit;
    string PoolHint => PoolLimit == int.MaxValue ? "" : $" (try --object-limit {PoolLimit + 1} or MCP objectLimit {PoolLimit + 1})";
    readonly Dictionary<string, int> _pooled = new();
    // A field can be read again after a write through an alias. Its
    // pre-existing target held its invariant at entry. Use that snapshot
    // on every path. Inputs (including unfinished receivers)
    // have their own entry rules, and fresh objects have no such guarantee.
    int _firstNonInput;
    ImmutableDictionary<int, string>? _entryMemory;
    static string ObjectKey(string where, string type) => where + " " + type;
    string FieldLocation(ImmutableDictionary<int, string> mem, RefV field) =>
        $"{MemoryVersion(mem, field.Mem)} {field.Offset.Smt}";

    Val LoadObjectReference(ImmutableDictionary<int, string> mem, RefV field, string type) =>
        ObjectFrom(LoadMem(mem, field, 4), type, FieldLocation(mem, field));

    Val FieldObject(State st, RefV field, string type, string where)
    {
        Val value = LoadObjectReference(st.Mem, field, type);
        // CheckFieldInputs establishes only direct object fields of
        // inputs. A field reached through another object has no such fact.
        // Havoc only versions regions already materialized. A newly
        // discovered target may now contain arbitrary bytes, even though
        // Initial still supplies its memory. Withhold the entry assumption.
        if (_inInvariant == 0 && !_escapedAll && field.Mem < _firstNonInput
            && _regions[field.Mem].Fields is { IsValueType: false } layout
            && layout.Fields.Any(f => f.Slot.Kind == 'o' && f.Slot.Type == type && (ulong)f.Offset == field.Offset.K)
            && ArgumentInvariant(type) is { } inv)
        {
            Val original = LoadMem(_entryMemory ?? throw new Unsupported("missing entry memory"), field, 4);
            foreach (int k in ObjectRegions(value))
            {
                if (k < _firstNonInput || !_poolMem.ContainsKey(k)) continue;
                Cond selected = _s.Compare("=", original, IdOf(k));
                if (selected.K == false) continue;
                Val target = new("object", 0, null, Ref: new(k, Smt.Const(0, 64)));
                Cond held = RunInvariant(inv, target, _s.And(st.Path, selected), _entryMemory, null, where);
                st.Path = _s.Or(_s.And(st.Path, _s.Not(selected)), held);
            }
        }
        return value;
    }

    // A contracted getter can rely on a field's entry invariant. Its
    // caller might have broken that invariant through an alias, even
    // when the getter itself writes nothing. Check the current target.
    void CheckFieldInputs(State st, Val arg, MethodRef callee, MethodRef method, int pc)
    {
        if (arg == null || arg.IsNullLiteral || arg.Ref == null && arg.Obj == null)
            return;
        foreach (int k in ObjectRegions(arg))
        {
            if (_regions[k].Fields is not { IsValueType: false } layout) continue;
            foreach (var (_, offset, slot) in layout.Fields)
            {
                if (slot.Kind != 'o' || ArgumentInvariant(slot.Type) is not { } inv)
                    continue;
                Val id = ObjectId(arg) ?? throw new Unsupported("a contract field on a partial object");
                Cond selected = _s.Compare("=", id, IdOf(k));
                Cond other = _s.And(st.Path, _s.Not(selected));
                st.Path = _s.And(st.Path, selected);
                string where = Where(method, pc);
                Val obj = FieldObject(st, new(k, Smt.Const((ulong)offset, 64)), slot.RequireType(), where);
                Cond valid = RunInvariant(inv, obj, st.Path, st.Mem,
                    $"breaks the invariant of {TypeShort(slot.RequireType())} before calling {Short(callee.Key)}", where, method, pc);
                st.Path = _s.Or(other, valid);
            }
        }
    }

    // The memory of an object first met in a field, as it was before the
    // spec ran.
    readonly Dictionary<int, string> _poolMem = new();
    // A field read again from the same memory is the same reference.
    readonly Dictionary<string, Val> _loaded = new();
    // Objects the spec made whose id was stored in memory: the only ones
    // a field can hold (all of them after a call whose memory is anything).
    readonly HashSet<int> _escaped = new();
    bool _escapedAll;

    // An object there before the spec ran, in memory of its own: its fields
    // anything, but a field holding an object holds one of those. Its first
    // memory is every state's until one writes it.
    int MakeObject(string name, string type, bool exact, bool replayConstructor = true)
    {
        Layout l = LayoutOf(type);
        _regions.Add(new(name, Smt.Const((ulong)l.Size, 64), IsObject: true, Logical: true, Fields: l, Exact: exact, PreExisting: true));
        int region = _regions.Count - 1;
        string fn = _s.FreshMem($"obj{region}_mem");
        if (SharedListOf(type) is { } shared) fn = SharedListMemory(shared, fn, nonNull: false);
        _poolMem[region] = fn;
        FirstIds(region, fn);
        if (exact && replayConstructor)
            Constructed(region, fn);
        if (!_opaqueTypes.Contains(type)) _shownObjects.Add(region);
        return region;
    }

    // Inside Constructed: an object reached past what is modelled is a
    // doubt (the run's result is dropped), not the spec's failure.
    int _constructing;

    // An object of exactly its type was made by one of its constructors:
    // its fields set only there (readonly) hold what one stores, given any
    // arguments (F#'s union case keeps its Tag so). Nothing is asserted when
    // a constructor can't be run, or might fail on the way.
    void Constructed(int region, string fn, Cond? isNull = null)
    {
        string type = _regions[region].RequireLayout().Type;
        // A struct's value needn't come from a constructor: default(S), or
        // `this = other` in one of its methods.
        if (!world.Types.TryGetValue(type, out var d) || d is not var (m, th) || IsValueType(m, m.R.GetTypeDefinition(th)))
            return;
        var fixedFields = InitOnly(type);
        Layout? l = _regions[region].Fields;
        // Replaying a constructor tells us nothing about reference identities.
        if (l is null || fixedFields is null || !l.Fields.Where((f, i) => fixedFields[i]).Any(f => f.Slot.Kind == 's'))
            return;
        // A constructor may pass this object to the spec before setting
        // its readonly fields. Final values would rule out that call.
        var copies = !m.IsFSharp && fixedFields.All(f => f) && _code.HasAttribute(_self.H, "StateMachineAttribute")
            ? VerifiedWorkflowCopies(m, th, l) : null;
        if (copies == null && ConstructorsLetOut(m, th).Lets)
            return;
        var ways = new List<string>();
        int ctorNo = 0;
        foreach (var mh in m.R.GetTypeDefinition(th).GetMethods())
        {
            var md = m.R.GetMethodDefinition(mh);
            if (m.R.GetString(md.Name) != ".ctor" || (md.Attributes & MethodAttributes.Static) != 0)
                continue;
            // A verified field-for-field copy only reproduces a tuple
            // already produced by one of the other constructors.
            if (copies?.Contains(mh) == true) continue;
            ctorNo++;
            var sig = md.DecodeSignature(new TypeText(m), null);
            string key = World.Key(type, ".ctor", sig);
            var args = new Val[sig.ParameterTypes.Length + 1];
            _regions.Add(new($"{type} made", Smt.Const((ulong)l.Size, 64), IsObject: true, Logical: true, Fields: l, Exact: true));
            int made = _regions.Count - 1;
            args[0] = new("object", 0, null, Ref: new(made, Smt.Const(0, 64)), Null: Cond.False);
            List<Return> rets;
            int doubts = _quietDoubts, narrowed = _replayNarrowed;
            int before = _regions.Count;
            // What the replay escapes isn't the spec's.
            var escaped = _escaped.ToHashSet();
            bool escapedAll = _escapedAll;
            _quiet++;
            _constructing++;
            try
            {
                for (int i = 1; i < args.Length; i++)
                {
                    Slot slot = SlotOf(sig.ParameterTypes[i - 1]);
                    string arg = $"r{region}_new{ctorNo}_a{i}";
                    if (slot.Kind == 's')
                        args[i] = _s.Resize(FreshScalar(arg, slot), slot.StackWidth, slot.Signed);
                    else if (slot.Kind == 'r' && slot.Type is not null)
                    {
                        // Null, or an object past what is modelled.
                        Val id = _s.Fresh(arg, 32);
                        args[i] = id with { Width = 0, Null = _s.Compare("=", id, Smt.Const(0, 32)), Obj = new([], "an object passed to a constructor") };
                    }
                    else if (slot.Kind == 't')
                        args[i] = StringOf(_s.Fresh(arg, 32));  // any string, null too (code not proved may pass it)
                    else
                        throw new Unsupported("a constructor argument");
                }
                rets = Run(new MethodRef(m, mh, key), args, [], Cond.True, ImmutableDictionary<int, string>.Empty.SetItem(made, ZeroMem()));
            }
            catch (Unsupported) { return; }
            finally
            {
                _quiet--;
                _constructing--;
                _escaped.Clear();
                _escaped.UnionWith(escaped);
                _escapedAll = escapedAll;
                // The replay's objects are no objects of the spec's: no field
                // holds one, and no counterexample names one (but what a
                // static constructor made on the way, which is).
                _regions[made] = _regions[made] with { IsObject = false };
                for (int k = before; k < _regions.Count; k++)
                    if (_regions[k].IsObject && !_staticObjects.Contains(k))
                        _regions[k] = _regions[k] with { IsObject = false };
            }
            if (_quietDoubts != doubts)
                return;
            // A replay narrowed on a string's throw: some return must be
            // possible, or the facts below would say no object exists.
            // (One that can't, always throws: it makes no object, the others'
            // facts still hold. No answer: none is said, of any constructor.)
            if (_replayNarrowed != narrowed)
            {
                string answer = Answer(rets.Aggregate(Cond.False, (c, r) => _s.Or(c, r.Path)));
                if (answer == "unsat")
                    continue;
                if (answer != "sat")
                    return;
            }
            foreach (var ret in rets)
            {
                var same = new List<string> { ret.Path.Smt };
                for (int i = 0; i < l.Fields.Count; i++)
                {
                    if (!fixedFields[i])
                        continue;
                    var (_, offset, slot) = l.Fields[i];
                    // An object it stores may be one the constructor made,
                    // while the input's holds one there before the spec ran
                    // (FirstIds): nothing is said of it.
                    // (A string field the same: FirstIds may take it as non-null.)
                    if (slot.Kind is 'o' or 'z' or 'a' or 'D' or 'l' || slot.Cases != null || slot.Type is not null && HoldsObjects(slot.Type))
                        continue;
                    int bytes = slot.Bits / 8;
                    Val mine = LoadMem(ImmutableDictionary<int, string>.Empty.SetItem(region, fn), new(region, Smt.Const((ulong)offset, 64)), bytes);
                    Val theirs = LoadMem(ret.Mem, new(made, Smt.Const((ulong)offset, 64)), bytes);
                    same.Add($"(= {mine.Smt} {theirs.Smt})");
                }
                ways.Add($"(and {string.Join(" ", same)})");
            }
        }
        if (ways.Count > 0)
        {
            if (isNull != null) ways.Add(isNull.Smt);
            _s.Defs.Append($"(assert (or {string.Join(" ", ways)}))\n");
        }
    }

    // A struct with an object in it (a union's case), at any depth.
    // Past the depth limit: taken to hold them (the safe answer).
    bool HoldsObjects(string type, int depth = 0)
        => depth >= 16 || !FrameworkTime(type) && !world.Enums.ContainsKey(type) && world.Types.ContainsKey(type)
           && LayoutOf(type).Fields.Any(f => f.Slot.Kind is 'o' or 'a' || f.Slot.Cases != null || f.Slot.Kind == 's' && f.Slot.Type is not null && HoldsObjects(f.Slot.Type, depth + 1));

    // For each field of a class's layout (Lay's order): whether only a
    // constructor sets it (readonly). Reinterpreting a class or one of
    // its bases can write a field without naming it in a store.
    List<bool>? InitOnly(string type)
    {
        if (!world.Types.TryGetValue(type, out var d) || d is not var (m, th) || MayReinterpret(type))
            return null;
        var td = m.R.GetTypeDefinition(th);
        var list = new List<bool>();
        string? baseType = td.BaseType.IsNil ? null : m.TypeName(td.BaseType);
        if (baseType is not null and not "System.Object")
        {
            if (InitOnly(baseType) is not { } inherited)
                return null;
            list.AddRange(inherited);
        }
        foreach (var fh in td.GetFields())
        {
            var fd = m.R.GetFieldDefinition(fh);
            if ((fd.Attributes & FieldAttributes.Static) == 0)
                list.Add((fd.Attributes & FieldAttributes.InitOnly) != 0
                    && !world.StoredOutsideCtors.Contains(type + "::" + m.R.GetString(fd.Name)));
        }
        return list;
    }

    // A pre-existing object's fields that hold objects hold ones there
    // before the spec ran (unless something wrote memory as anything).
    void FirstIds(int region, string fn)
    {
        if (_escapedAll)
        {
            if (_awaits)
                RequiredIds(region, fn);
            return;
        }
        // In a proof of F# code, a field of an F# type in an F# type (and
        // its bases F#'s too: a C# base's field may be left null) isn't null
        // either (F# can't make it so but with Unchecked.defaultof). C# code
        // can make one with null, so its proofs don't take that. A field
        // whose nullable annotation says never null isn't (every store into
        // one is checked, see Stfld); one that says `| null` may be.
        var layout = _regions[region].RequireLayout();
        if (!layout.IsValueType && layout.Fields.Any(field => !field.Slot.Opaque && RequiredField(field.Slot, _code, layout.Type)))
            AssumesInitialized.Add(layout.Type);
        foreach (var (name, offset, slot) in layout.Fields)
            if (slot.Cases is { } cases)
            {
                Val bits = LoadMem(ImmutableDictionary<int, string>.Empty.SetItem(region, fn),
                    new(region, Smt.Const((ulong)offset, 64)), slot.Bits / 8);
                AssumeCaseInput(bits, cases);
                foreach (var (part, at, error) in RecordListArms(cases))
                    InitialListField(region, fn, (ulong)(offset + at / 8), FieldShown(name) + (error ? ".Error" : ".Ok"),
                        part, CaseBits(bits, at, part.Bits));
            }
            else if (slot.Kind == 'a')
            {
                // An array: one there before too; non-null in a class as
                // its annotation says (a struct's may be default).
                Val id = LoadMem(ImmutableDictionary<int, string>.Empty.SetItem(region, fn), new(region, Smt.Const((ulong)offset, 64)), 4);
                _s.Defs.Append($"(assert (bvult {id.Smt} (_ bv{NewIds} 32)))\n");
                if (slot.Nullness == 1 && !layout.IsValueType)
                    _s.Defs.Append($"(assert (not (= {id.Smt} (_ bv0 32))))\n");
            }
            else if (slot.Kind is 'o' or 'D')
            {
                Val id = LoadMem(ImmutableDictionary<int, string>.Empty.SetItem(region, fn), new(region, Smt.Const((ulong)offset, 64)), 4);
                _s.Defs.Append($"(assert (bvult {id.Smt} (_ bv{NewIds} 32)))\n");
                // Constrain only fresh memory. An opaque field's constructor
                // dependency is recorded lazily when the field is read.
                if (RequiredField(slot, _code, layout.Type))
                    _s.Defs.Append($"(assert (not (= {id.Smt} (_ bv0 32))))\n");
            }
            else if (slot.Kind == 'l')
            {
                Val bits = LoadMem(ImmutableDictionary<int, string>.Empty.SetItem(region, fn),
                    new(region, Smt.Const((ulong)offset, 64)), 8);
                _s.Defs.Append($"(assert (bvult ((_ extract 63 32) {bits.Smt}) (_ bv{NewIds} 32)))\n");
                if (RequiredField(slot, _code, layout.Type))
                    _s.Defs.Append($"(assert (not (= {bits.Smt} (_ bv0 64))))\n");
                if (!UnsharedItems(slot)) InitialListField(region, fn, (ulong)offset, name, slot, bits);
            }
            else if (slot.Kind == 'z' && RequiredField(slot, _code, layout.Type) && !layout.IsValueType)
            {
                Val id = LoadMem(ImmutableDictionary<int, string>.Empty.SetItem(region, fn), new(region, Smt.Const((ulong)offset, 64)), 4);
                _s.Defs.Append($"(assert (not (= {id.Smt} (_ bv0 32))))\n");
            }
            else if (slot.Kind == 's' && slot.Type is not null)
                StructIds(region, fn, slot.Type, offset);
    }

    // Can the method checked suspend, so other code writes its objects?
    bool _awaits;

    // Memory after an await. Other code may have stored anything a field's
    // type allows, which is never null in one that FirstIds takes as not
    // null. The method's own stores are checked against that too (Stfld).
    ImmutableDictionary<int, string> AwaitHavoc(ImmutableDictionary<int, string> mem)
    {
        // A restarted loop uses an earlier snapshot, but ObjectFrom can
        // select objects allocated since then, even on another path. Give
        // those objects arbitrary memory with the same required fields.
        for (int k = 0; k < _regions.Count; k++)
            if (_regions[k] is { IsObject: true, PreExisting: false } && !mem.ContainsKey(k))
                mem = mem.Add(k, Initial(k));
        var after = Havoc(mem);
        foreach (var (region, fn) in after)
            if (mem.GetValueOrDefault(region) != fn && _regions[region].IsObject)
                RequiredIds(region, fn);
        return after;
    }

    void RequiredIds(int region, string fn)
    {
        if (_regions[region].Fields is not { IsValueType: false } layout)
            return;
        foreach (var (_, offset, slot) in layout.Fields)
        {
            // An option's payload has the same rule, though None is null.
            bool required = RequiredField(slot, _code, layout.Type);
            if (!required && slot.Cases == null)
                continue;
            if (required && !slot.Opaque)
                AssumesInitialized.Add(layout.Type);
            Val bits = LoadMem(ImmutableDictionary<int, string>.Empty.SetItem(region, fn),
                new(region, Smt.Const((ulong)offset, 64)), slot.Bits / 8);
            Cond valid = slot.Cases is { } cases ? ValidCaseBits(bits, cases) : _s.NonZero(bits);
            if (valid.K != true)
                _s.Defs.Append($"(assert {valid.Smt})\n");
        }
    }

    // The objects a struct in an object holds (a union's case, say) were
    // there before the spec ran too.
    void StructIds(int region, string fn, string type, int at)
    {
        if (FrameworkTime(type))
        {
            var raw = LoadMem(ImmutableDictionary<int, string>.Empty.SetItem(region, fn),
                new(region, Smt.Const((ulong)at, 64)), SlotOf(type).Bits / 8);
            AssumeTicks(raw.Smt, type);
            return;
        }
        if (FrameworkRune(type))
        {
            AssumeRune(LoadMem(ImmutableDictionary<int, string>.Empty.SetItem(region, fn),
                new(region, Smt.Const((ulong)at, 64)), 4));
            return;
        }
        if (world.Enums.ContainsKey(type) || !world.Types.TryGetValue(type, out var d) || d is not var (m, h)
            || !IsValueType(m, m.R.GetTypeDefinition(h)))
            return;
        foreach (var (_, offset, slot) in LayoutOf(type).Fields)
            if (slot.Kind is 'o' or 'a')
            {
                Val id = LoadMem(ImmutableDictionary<int, string>.Empty.SetItem(region, fn), new(region, Smt.Const((ulong)(at + offset), 64)), 4);
                _s.Defs.Append($"(assert (bvult {id.Smt} (_ bv{NewIds} 32)))\n");
            }
            else if (slot.Cases is { } cases)
                AssumeCaseInput(LoadMem(ImmutableDictionary<int, string>.Empty.SetItem(region, fn),
                    new(region, Smt.Const((ulong)(at + offset), 64)), slot.Bits / 8), cases);
            else if (slot.Kind == 's' && slot.Type is not null)
                StructIds(region, fn, slot.Type, at + offset);
    }

    // A type and each of its bases (but object) defined in F#.
    bool AllFSharp(string? type)
    {
        for (int depth = 0; type is not null && type != "System.Object" && depth < 32; depth++)
        {
            if (!world.Types.TryGetValue(OpenName(type), out var d) || d is not var (dm, dh) || !dm.IsFSharp)
                return false;
            var bt = dm.R.GetTypeDefinition(dh).BaseType;
            type = bt.IsNil ? null : dm.TypeName(bt);
        }
        return type is null || type == "System.Object";
    }

    // A struct input's fields holding objects (a union's case, maybe in a
    // struct in it) hold ones there before the spec ran.
    void InputIds(string bits, string type, int at)
    {
        if (FrameworkTime(type))
        {
            AssumeTicks($"((_ extract {at * 8 + SlotOf(type).Bits - 1} {at * 8}) {bits})", type);
            return;
        }
        if (FrameworkRune(type))
        {
            AssumeRune(new($"((_ extract {at * 8 + 31} {at * 8}) {bits})", 32, null));
            return;
        }
        if (world.Enums.ContainsKey(type) || !world.Types.TryGetValue(type, out var d) || d is not var (m, h)
            || !IsValueType(m, m.R.GetTypeDefinition(h)))
            return;
        foreach (var (_, offset, slot) in LayoutOf(type).Fields)
            if (slot.Kind is 'o' or 'a')
                _s.Defs.Append($"(assert (bvult ((_ extract {8 * (at + offset) + 31} {8 * (at + offset)}) {bits}) (_ bv{NewIds} 32)))\n");
            else if (slot.Cases is { } cases)
                AssumeCaseInput(_s.Name($"((_ extract {8 * (at + offset) + slot.Bits - 1} {8 * (at + offset)}) {bits})", slot.Bits), cases);
            else if (slot.Type is not null && slot.Kind == 's')
                InputIds(bits, slot.Type, at + offset);
    }

    // Objects shown in a counterexample: inputs' and those reached.
    readonly List<int> _shownObjects = new();

    // A reference read from a field of type `type`: null, an object already
    // modelled that can be one, or one not seen yet (of each type it can
    // be, while there are fewer than PoolLimit of that type).
    // A method's result may also be one of the objects the caller made and
    // passed it (made), which no field holds.
    Val ObjectFrom(Val id, string type, string where, IEnumerable<int>? made = null)
    {
        // Constructed's replay of a constructor would use up the spec's pool
        // (and replay each new object's constructors in turn): it gives up.
        if (_constructing > 0)
            throw new Unsupported("a constructor that reads an object field");
        string key = ObjectKey(where, type);
        if (_loaded.TryGetValue(key, out Val? known))
            return known;
        var madeHere = made?.ToHashSet() ?? [];
        // Include the singleton before enumerating possible references.
        // A contract can name it even if its caller has never loaded it.
        bool hasNullWriter = type == TextWriterType && NullWriter()?.Ref != null;
        var regions = new List<int>();
        for (int k = 0; k < _regions.Count; k++)
            if (_regions[k].IsObject && (madeHere.Contains(k) || _regions[k].PreExisting || _escapedAll || _escaped.Contains(k)) && CanBe(k, type))
                regions.Add(k);
        string? beyond = null;
        var types = ConcreteTypes(type);
        if (types is null && UnionCases(type) is not null)
            throw new Unsupported($"a union {TypeShort(type)} with a case of an open type");
        string[] subtypes = types == null ? WriterSubtypes(type) : [];
        foreach (string t in types ?? [type, .. subtypes])
        {
            if (types is not null && Singletons(t) is { } singles)
            {
                regions.AddRange(singles.Except(regions));
                continue;
            }
            int n = _pooled.GetValueOrDefault(t);
            if (n >= PoolLimit)
            {
                beyond = $"reaches more {TypeShort(t)} objects than the {PoolLimit} modelled{PoolHint}";
                continue;
            }
            _pooled[t] = n + 1;
            int region = MakeObject($"{TypeShort(t)}#{n + 1}", t, types is not null || t != type && IsSealed(t));
            if (hasNullWriter || subtypes.Length != 0) MarkWriterRegion(region, subtypes);
            regions.Add(region);
        }
        Val v = new(id.Smt, 0, id.K, Null: _s.Compare("=", id, Smt.Const(0, 32)), Obj: new(regions.ToArray(), beyond, type));
        _loaded[key] = v;
        return v;
    }

    // Can this object be one of `type`? One of an open type (its own type
    // or one derived from it) as `type`, derived from its own, can't be
    // laid out here.
    bool CanBe(int region, string type, bool cases = true)
    {
        // A union holds one of its cases, boxed: one of those it can be (a
        // case that is a union is that union's boxed value, not its cases).
        if (cases && UnionCases(type) is { } unionCases)
        {
            // One case that may be it answers, whatever another can't tell.
            Unsupported? unsure = null;
            foreach (string c in unionCases)
                try
                {
                    if (CanBe(region, c, cases: false))
                        return true;
                }
                catch (Unsupported e) { unsure ??= e; }
            return unsure is null ? false : throw unsure;
        }
        Region r = _regions[region];
        // An iterator is never one of the records yielded by its loop.
        if (r.Iterator != null && RecordState(type)) return false;
        string own = r.RequireLayout().Type;
        if (CellApart(own, type))
            return false;
        if (OpaqueCanBe(own, type) is bool opaque)
            return opaque;
        if (IsA(own, type, cases: cases) != false)
            return true;
        if (!r.Exact && Related(own, type) && !_writerAlternatives.Contains((region, type)))
            throw OpenTypeTest(region, type, $"a reference of type {type} that may be {r.Name}, of type {own}");
        return false;
    }

    // A C# 15 union (`union Outcome(Ok, Err)`, a struct marked [Union]):
    // the types of its cases, one per constructor; null for another type.
    readonly Dictionary<string, List<string>?> _unionCases = new();
    static bool StoresItsArgument(Module m, MethodDefinition md, int field, string param)
    {
        if (md.RelativeVirtualAddress == 0)
            return false;
        var il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
        if (il.ReadByte() != 0x02 || il.ReadByte() != 0x03)  // ldarg.0, ldarg.1
            return false;
        int op = il.ReadByte();
        if (op == 0x8C)  // box T: of the argument's type (not `(E2)e`)
        {
            if (m.TypeName(MetadataTokens.EntityHandle(il.ReadInt32())) != param)
                return false;
            op = il.ReadByte();
        }
        return op == 0x7D && il.RemainingBytes == 5 && il.ReadInt32() == field && il.ReadByte() == 0x2A;  // stfld field, ret
    }

    // An unresolved type parameter could stand for any of the inputs.
    bool MayReinterpret(string type) => ReinterpretSite(type) != null;

    // Is `inner` the struct `outer`, or among its fields at any depth?
    bool Holds(string outer, string inner, int depth = 0)
    {
        if (outer == inner || depth >= 16)
            return true;
        // Substitute type arguments into actual struct fields. A List<U>
        // field holds a reference, whereas a ValueTuple<U, int> embeds U.
        int lt = outer.EndsWith('>') ? World.GenericArgsAt(outer) : -1;
        string[] args = lt < 0 ? [] : World.SplitArgs(outer[(lt + 1)..^1]);
        if (!world.Types.TryGetValue(lt < 0 ? outer : outer[..lt], out var d) || d is not var (m, h))
            return args.Any(t => Holds(t, inner, depth + 1));
        var td = m.R.GetTypeDefinition(h);
        return IsValueType(m, td) && td.GetFields().Select(m.R.GetFieldDefinition)
            .Any(fd => (fd.Attributes & FieldAttributes.Static) == 0 && Holds(fd.DecodeSignature(new TypeText(m), args), inner, depth + 1));
    }

    List<string>? UnionCases(string type)
    {
        if (_unionCases.TryGetValue(type, out var known))
            return known;
        List<string>? cases = null;
        if (world.Types.TryGetValue(type, out var d) && d is var (m, h))
        {
            var td = m.R.GetTypeDefinition(h);
            // The compiler's has one field, the case (Value, an object): a
            // hand-written one with more, or another, isn't read as a union.
            if (IsValueType(m, td) && m.Has(td.GetCustomAttributes(), "System.Runtime.CompilerServices.UnionAttribute")
                && td.GetFields().Where(fh => (m.R.GetFieldDefinition(fh).Attributes & FieldAttributes.Static) == 0).ToList() is [var holder]
                && Primitive(m.R.GetFieldDefinition(holder).DecodeSignature(new TypeText(m), null)) == "Object"
                // private and readonly: only its constructors set it (and
                // no method writes it through its address, Unsafe.AsRef)
                && (m.R.GetFieldDefinition(holder).Attributes & (FieldAttributes.FieldAccessMask | FieldAttributes.InitOnly))
                    == (FieldAttributes.Private | FieldAttributes.InitOnly)
                && !world.StoredOutsideCtors.Contains(type + "::" + m.R.GetString(m.R.GetFieldDefinition(holder).Name))
                // nor through a raw pointer, Unsafe.As or MemoryMarshal,
                // on it or on a struct holding it (a type parameter there
                // may be it)
                && !MayReinterpret(type))
            {
                cases = [];
                int holderToken = MetadataTokens.GetToken(holder);
                foreach (var mh in td.GetMethods())
                {
                    var md = m.R.GetMethodDefinition(mh);
                    if (m.R.GetString(md.Name) != ".ctor")
                        continue;
                    // Each constructor stores its one argument and nothing
                    // else (the compiler's: ldarg.0, ldarg.1, box T?, stfld,
                    // ret); a hand-written one may store anything.
                    if (md.DecodeSignature(new TypeText(m), null) is not { ParameterTypes: [var c] }
                        || !StoresItsArgument(m, md, holderToken, c))
                    {
                        cases = null;
                        break;
                    }
                    cases.Add(c);
                }
            }
        }
        return _unionCases[type] = cases;
    }

    // The F# union a type is ([CompilationMapping(SumType)]) or is a case
    // class of (nested in it, derived from it); null for another type.
    readonly Dictionary<string, string?> _fsharpUnions = new();
    string? FSharpUnion(string type)
    {
        if (type is null)
            return null;
        if (_fsharpUnions.TryGetValue(type, out var known))
            return known;
        string? found = null;
        if (world.Types.TryGetValue(type, out var d) && d is var (m, h) && m.IsFSharp)
        {
            var td = m.R.GetTypeDefinition(h);
            if (IsSumType(m, td))
                found = type;
            else if (!td.GetDeclaringType().IsNil && !td.BaseType.IsNil
                && m.TypeName(td.BaseType) == m.TypeName(td.GetDeclaringType())
                && IsSumType(m, m.R.GetTypeDefinition(td.GetDeclaringType())))
                found = m.TypeName(td.GetDeclaringType());
        }
        return _fsharpUnions[type] = found;
    }

    static bool IsSumType(Module m, TypeDefinition td) => m.HasFSharpKind(td, Module.FSharpKind.SumType);

    // Is every object of `type` also one of `of`? Null when a type on the
    // way isn't read.
    // cases: whether one of a union's cases counts as the union (what a
    // union's field can hold); a type test asks for the boxed type itself.
    bool? IsA(string type, string of, int depth = 0, bool cases = true)
    {
        if (type == of || of == "System.Object")
            return true;
        // A nested case inherits its own union instantiation. Other closed
        // F# records and union cases are disjoint, even with the same head.
        if (ClosedUnionRoot(type) == of) return true;
        if (ClosedFSharpClass(of) && ClosedFSharpClass(type))
            return false;
        if (depth > 32)
            return null;
        // Unknown (a type not read on the way) only if nothing else says yes.
        bool unknown = false;
        // One of a union's cases is the union's.
        if (cases && UnionCases(of) is { } unionCases)
        {
            bool? any = false;
            foreach (string c in unionCases)
                switch (IsA(type, c, depth + 1, cases: false))
                {
                    case true: return true;
                    case null: any = null; break;
                }
            return any;
        }
        // An interface makes a type one of other interfaces only: for a
        // class they aren't read (F#'s types implement some that may not be
        // among the assemblies).
        bool ofClass = world.Types.TryGetValue(of, out var od) && od is var (om, oh)
            && (om.R.GetTypeDefinition(oh).Attributes & TypeAttributes.Interface) == 0;
        for (string? t = type; t is not null;)
        {
            if (t == of)
                return true;
            if (ofClass && t == "System.Object")
                return unknown ? null : false;
            // The same generic type with other arguments (IOut<string> for
            // IOut<object>): variance isn't modelled, so it may be.
            if (of.Contains('<') && OpenName(t) == OpenName(of))
                unknown = true;
            if (!world.Types.TryGetValue(OpenName(t), out var d) || d is not var (dm, dh))
            {
                unknown = true;
                break;
            }
            var td = dm.R.GetTypeDefinition(dh);
            // A COM class's object is any interface QueryInterface says.
            if ((td.Attributes & TypeAttributes.Import) != 0 && !ofClass)
                unknown = true;
            foreach (var ih in td.GetInterfaceImplementations())
            {
                if (ofClass)
                    break;
                string name = dm.TypeName(dm.R.GetInterfaceImplementation(ih).Interface);
                // (Its objects say what interfaces they are, at run time.)
                if (name == Idic)
                    unknown = true;
                bool? one = name == of ? true : IsA(name, of, depth + 1);
                if (one == true)
                    return true;
                if (one is null)
                    unknown = true;
            }
            t = td.BaseType.IsNil ? null : dm.TypeName(td.BaseType);
        }
        return unknown ? null : false;
    }

    // The types an object declared as `type` can be, when every one is
    // known: sealed, or a closed hierarchy (only its own assembly can derive
    // from it: not visible outside it, or no constructor it can call), each
    // class of it that isn't abstract. Null for an open one.

    List<string>? ConcreteTypes(string type)
    {
        lock (world.ConcreteTypes)
        {
            if (!world.ConcreteTypes.TryGetValue(type, out var list))
                world.ConcreteTypes[type] = list = FindConcreteTypes(type);
            return list;
        }
    }

    List<string>? FindConcreteTypes(string type)
    {
        if (ClosedUnionRoot(type) != null && !IsSealed(OpenName(type))) return null;
        if (ClosedFSharpClass(type)) return [type];
        // A union's object is one of its cases': a struct case boxed.
        if (UnionCases(type) is { } cases)
        {
            var all = new List<string>();
            foreach (string c in cases)
            {
                if (world.Types.TryGetValue(c, out var cd) && cd is var (cm, ch) && IsValueType(cm, cm.R.GetTypeDefinition(ch)))
                    all.Add(c);
                else if (ConcreteTypes(c) is { } ts)
                    all.AddRange(ts);
                else
                    return null;
            }
            return all.Distinct().ToList();
        }
        // Types the runtime makes instances of without a class in metadata
        // (int[] is an Array, a boxed enum an Enum, a struct a ValueType, a
        // delegate's type may be in an assembly not read): open, though no
        // one else can call their constructors.
        if (type is "System.Array" or "System.Enum" or "System.ValueType" or "System.Delegate" or "System.MulticastDelegate")
            return null;
        if (!world.Types.TryGetValue(type, out var d) || d is not var (m, h))
            return null;
        var td = m.R.GetTypeDefinition(h);
        if ((td.Attributes & TypeAttributes.Sealed) != 0)
            return [type];
        if (td.GetGenericParameters().Count > 0 || !Closed(m, td) || !FriendsRead(m))
            return null;
        // On .NET, IDynamicInterfaceCastable and COM can supply implementations
        // absent from metadata. Zerocore uses only the static interface map.
        bool isInterface = (td.Attributes & TypeAttributes.Interface) != 0;
        if (isInterface && !UsesZeroCore())
            return null;
        var list = new List<string>();
        // Its own assembly's types, and its friends' ([InternalsVisibleTo]),
        // which FriendsRead found among those read.
        foreach (Module mm in world.Modules)
        foreach (var th in mm.R.TypeDefinitions)
        {
            if (mm == m && th == h)
                continue;
            var t = mm.R.GetTypeDefinition(th);
            if ((t.Attributes & TypeAttributes.Interface) != 0 || t.BaseType.IsNil)
                continue;
            string name = mm.TypeName(th);
            // A struct that implements it is one too, boxed: not laid out
            // as the hierarchy's classes are.
            // An unresolved interface chain may hide an implementation.
            // For a closed class we see every direct subclass, even
            // when its name collides. Reject that subclass itself, including
            // abstract bases, before descendants could be lost to ambiguity.
            // Look at each candidate by definition, since the compiler's
            // embedded attributes can have the same names in many assemblies.
            bool? isA = IsA(mm, t, type);
            if (isA is null && isInterface || isA == true && world.Types[name] == null)
                return null;
            if (IsValueType(mm, t))
            {
                if (isA == true)
                    return null;
                continue;
            }
            // A class whose bases leave the assemblies read derives from a
            // type of another assembly, so not from this closed one.
            if (isA != true)
                continue;
            // Each class of it closed too: one another assembly can derive
            // from opens the whole hierarchy.
            if (t.GetGenericParameters().Count > 0 || (t.Attributes & TypeAttributes.Sealed) == 0 && !(Closed(mm, t) && FriendsRead(mm)))
                return null;
            if ((t.Attributes & TypeAttributes.Abstract) == 0)
                list.Add(name);
        }
        if ((td.Attributes & (TypeAttributes.Abstract | TypeAttributes.Interface)) == 0)
            list.Insert(0, type);
        return list;
    }

    const string Idic = "System.Runtime.InteropServices.IDynamicInterfaceCastable";

    // Both runtimes ship a System.Private.CoreLib.dll, and --raw accepts
    // either. Identify zerocore by its runtime types in Object's own module.
    bool UsesZeroCore() =>
        world.Types.GetValueOrDefault("System.Object") is { } core
        && core.M.R.GetTypeDefinition(core.H).BaseType.IsNil && !ReferenceAssembly(core.M)
        && world.Types.GetValueOrDefault("System.Runtime.Platform")?.M == core.M
        && world.Types.GetValueOrDefault("Internal.Runtime.MethodTable")?.M == core.M
        && !world.Types.ContainsKey(Idic);

    // IsA for a type given by its definition.
    bool? IsA(Module m, TypeDefinition t, string of)
    {
        bool unknown = false;
        var names = t.GetInterfaceImplementations().Select(ih => m.TypeName(m.R.GetInterfaceImplementation(ih).Interface)).ToList();
        if (!t.BaseType.IsNil)
            names.Add(m.TypeName(t.BaseType));
        foreach (string n in names)
        {
            bool? one = IsA(n, of);
            if (one == true)
                return true;
            if (one is null)
                unknown = true;
        }
        return unknown ? null : false;
    }

    // (An assembly not read with [IgnoresAccessChecksTo] naming this one
    // could derive from its internal types too: such generated proxies are
    // assumed away.)
    // Are all the assemblies this one shows its internals to
    // ([InternalsVisibleTo]) among those read? One that isn't could derive
    // from its internal types or call its internal constructors.
    readonly Dictionary<Module, bool> _friendsRead = new();
    // Whether the assembly names friends ([InternalsVisibleTo]): their code
    // may call its internal NewX and isn't proved (only the specs' is), so
    // a union's private cases may be made with anything there.
    static bool HasFriends(Module m)
        => m.R.IsAssembly && m.R.GetAssemblyDefinition().GetCustomAttributes().Any(ca =>
            m.R.GetCustomAttribute(ca) is var a && (a.Constructor.Kind switch
            {
                HandleKind.MemberReference => m.TypeName(m.R.GetMemberReference((MemberReferenceHandle)a.Constructor).Parent),
                HandleKind.MethodDefinition => m.TypeName(m.R.GetMethodDefinition((MethodDefinitionHandle)a.Constructor).GetDeclaringType()),
                _ => null,
            }) == "System.Runtime.CompilerServices.InternalsVisibleToAttribute");

    static bool ReferenceAssembly(Module m)
        => m.R.IsAssembly && m.Has(m.R.GetAssemblyDefinition().GetCustomAttributes(), "System.Runtime.CompilerServices.ReferenceAssemblyAttribute");

    bool FriendsRead(Module m)
    {
        if (_friendsRead.TryGetValue(m, out bool known))
            return known;
        // A module without a manifest (a netmodule) has no friends of its own.
        bool all = true;
        foreach (var ca in m.R.IsAssembly ? m.R.GetAssemblyDefinition().GetCustomAttributes() : [])
        {
            var a = m.R.GetCustomAttribute(ca);
            string? attr = a.Constructor.Kind switch
            {
                HandleKind.MemberReference => m.TypeName(m.R.GetMemberReference((MemberReferenceHandle)a.Constructor).Parent),
                HandleKind.MethodDefinition => m.TypeName(m.R.GetMethodDefinition((MethodDefinitionHandle)a.Constructor).GetDeclaringType()),
                _ => null,
            };
            if (attr != "System.Runtime.CompilerServices.InternalsVisibleToAttribute")
                continue;
            var blob = m.R.GetBlobReader(a.Value);
            blob.ReadUInt16();  // prolog
            // "Name" or "Name, PublicKey=...": a strong-named friend is that
            // name with that key; one of the name but another key is not it.
            string[] parts = (blob.ReadSerializedString() ?? "").Split(',');
            string friend = parts[0].Trim();
            string? key = parts.Skip(1).Select(p => p.Trim()).FirstOrDefault(p => p.StartsWith("PublicKey=", StringComparison.OrdinalIgnoreCase))?["PublicKey=".Length..];
            if (!world.Modules.Any(x => x.R.IsAssembly && x.R.GetAssemblyDefinition() is var ad
                    && string.Equals(x.R.GetString(ad.Name), friend, StringComparison.OrdinalIgnoreCase)
                    // Its internal subclasses may be missing from a reference assembly.
                    && !ReferenceAssembly(x)
                    && (key is null || string.Equals(Convert.ToHexString(x.R.GetBlobBytes(ad.PublicKey)), key, StringComparison.OrdinalIgnoreCase))))
                all = false;
        }
        return _friendsRead[m] = all;
    }

    static bool Closed(Module m, TypeDefinition td)
    {
        // A reference assembly's types are stripped of what derives from
        // them inside it (internal classes); a COM interface is any object
        // the COM runtime casts to it.
        if (ReferenceAssembly(m) || (td.Attributes & TypeAttributes.Import) != 0)
            return false;
        // C# 15's `closed class`: the compiler lets only its own assembly
        // derive from it.
        // Its constructors carry [CompilerFeatureRequired("ClosedClasses")]
        // (not another feature's, which a compiler may know), so a compiler
        // that doesn't know `closed` but honours that (C# 11 on, VB) can't
        // call them; one a derived class could call without it opens it.
        // (Older compilers and IL are outside what is checked: README.)
        if ((td.Attributes & TypeAttributes.Interface) == 0
            && m.Has(td.GetCustomAttributes(), "System.Runtime.CompilerServices.IsClosedTypeAttribute")
            && td.GetMethods().All(mh => m.R.GetMethodDefinition(mh) is var cd
                && (m.R.GetString(cd.Name) != ".ctor"
                    || (cd.Attributes & MethodAttributes.MemberAccessMask) is not (MethodAttributes.Public or MethodAttributes.Family or MethodAttributes.FamORAssem)
                    || m.RequiresFeature(cd.GetCustomAttributes(), "ClosedClasses"))))
            return true;
        // Seen from outside its assembly: it and every type it is nested in
        // public.
        bool visible = true;
        for (var t = td; ; t = m.R.GetTypeDefinition(t.GetDeclaringType()))
        {
            var v = t.Attributes & TypeAttributes.VisibilityMask;
            if (v is not (TypeAttributes.Public or TypeAttributes.NestedPublic or TypeAttributes.NestedFamily or TypeAttributes.NestedFamORAssem))
                visible = false;
            if (t.GetDeclaringType().IsNil)
                break;
        }
        if (!visible)
            return true;
        if ((td.Attributes & TypeAttributes.Interface) != 0)
            return false;
        foreach (var mh in td.GetMethods())
        {
            var md = m.R.GetMethodDefinition(mh);
            if (m.R.GetString(md.Name) != ".ctor")
                continue;
            var a = md.Attributes & MethodAttributes.MemberAccessMask;
            if (a is MethodAttributes.Public or MethodAttributes.Family or MethodAttributes.FamORAssem)
                return false;
        }
        return true;
    }

    // A delegate type's constructor (Object, IntPtr): of a type that derives
    // from MulticastDelegate, not any class with that signature.
    bool IsDelegateCtor(string? key, bool strict = false)
    {
        if (key == null || !key.EndsWith("::.ctor(Object,IntPtr)Void", StringComparison.Ordinal))
            return false;
        return IsDelegateType(OpenName(key[..key.LastIndexOf("::", StringComparison.Ordinal)]), strict);
    }

    bool IsDelegateType(string type, bool strict)
    {
        // A type not read (the BCL's Func or Predicate when no CoreLib is,
        // in --raw): taken as a delegate where one is made (a constructor
        // given no ldftn pointer is refused there anyway); in the memory
        // analysis (strict) only the BCL's own delegate names, the rest may
        // write.
        if (!world.Types.TryGetValue(type, out var def))
            return !strict || type.StartsWith("System.Func`", StringComparison.Ordinal) || type.StartsWith("System.Action", StringComparison.Ordinal)
                || type is "System.Predicate`1" or "System.Comparison`1" or "System.Converter`2" or "System.EventHandler" or "System.EventHandler`1";
        return def is var (dm, dh)
            && dm.R.GetTypeDefinition(dh).BaseType is { IsNil: false } bt && dm.TypeName(bt) == "System.MulticastDelegate";
    }

    static string MethodName(string key)
        => key[(key.IndexOf("::", StringComparison.Ordinal) + 2)..key.IndexOf('(')];

    bool MatchesReferenceType(int region, string target)
    {
        Region source = _regions[region];
        string own = source.RequireLayout().Type;
        // A dynamic cast to a derived interface doesn't guarantee
        // the object will accept another cast to a base interface.
        if (!source.Exact && target != "System.Object" && world.Types.TryGetValue(OpenName(own), out var d)
            && d is var (tm, th) && (tm.R.GetTypeDefinition(th).Attributes & TypeAttributes.Interface) != 0)
            throw new Unsupported($"a type test ({TypeShort(target)}) of {source.Name}, an open interface");
        bool? isA = IsA(own, target, cases: false);
        // One of an open type may be of a type derived from it.
        if (isA is null || isA == false && !source.Exact && Related(own, target)
            && !_writerAlternatives.Contains((region, target)))
            throw OpenTypeTest(region, target, $"a type test ({TypeShort(target)}) of {source.Name}, which may be of a type derived from {TypeShort(own)}");
        return isA.Value;
    }

    // A class can remain open while sealing an inherited virtual slot.
    // Interfaces are different: a subclass may reimplement the interface.
    Callee? SealedOverride(Callee callee, string type)
    {
        var method = callee.RequireDefinition();
        var declaring = method.M.R.GetMethodDefinition(method.H).GetDeclaringType();
        if ((method.M.R.GetTypeDefinition(declaring).Attributes & TypeAttributes.Interface) != 0
            || type == DeclaringType(method) || IsA(type, DeclaringType(method), cases: false) != true)
            return null;
        var target = Override(callee, type);
        return target.Def is { } def && (def.M.R.GetMethodDefinition(def.H).Attributes & MethodAttributes.Final) != 0
            ? target : null;
    }

    // The method a virtual call on an object of exactly `type` runs.
    Callee Override(Callee callee, string type)
    {
        string name = callee.Key[(callee.Key.IndexOf("::", StringComparison.Ordinal) + 2)..callee.Key.IndexOf('(')];
        string declared = callee.Key[..callee.Key.IndexOf("::", StringComparison.Ordinal)];
        // A class's method: its slot, from the class that declares it down
        // to `type`. An override takes it over; a `new virtual` method
        // starts a slot of its own, which the call doesn't reach (nor what
        // overrides that one).
        // A generic base (B<int>) by its open name: one that declares a
        // method of the name may override it with a signature in its type
        // parameters, which a lookup by signature can't match: not known.
        var chain = new List<string>();
        for (string? t = type; t is not null;)
        {
            t = OpenName(t);
            chain.Add(t);
            if (t == declared || !world.Types.TryGetValue(t, out var d) || d is not var (dm, dh))
                break;
            var gtd = dm.R.GetTypeDefinition(dh);
            if (gtd.GetGenericParameters().Count > 0 && gtd.GetMethods().Any(mh => dm.R.GetString(dm.R.GetMethodDefinition(mh).Name) == name))
                throw new Unsupported($"which method a virtual call to {Short(callee.Key)} on a {type} runs (a generic base declares {name})");
            var bt = gtd.BaseType;
            t = bt.IsNil ? null : dm.TypeName(bt);
        }
        if (chain[^1] == declared)
        {
            Callee current = callee;
            // Below a `new virtual` method only an explicit .override of
            // the slot (IL can name it; C# can't) still takes it over.
            bool hidden = false;
            for (int i = chain.Count - 2; i >= 0; i--)
            {
                if (!world.Types.TryGetValue(chain[i], out var d) || d is not var (dm, dh))
                    throw new Unsupported($"which method a virtual call to {Short(callee.Key)} on a {type} runs");
                var td = dm.R.GetTypeDefinition(dh);
                Callee? next = null;
                // An explicit .override names the slot by the method that
                // filled it: the declared one, or one since (a covariant
                // override names its base's).
                foreach (var ih in td.GetMethodImplementations())
                {
                    var impl = dm.R.GetMethodImplementation(ih);
                    string slot = world.ResolveMethod(dm, impl.MethodDeclaration).Key;
                    if (slot == current.Key || slot == callee.Key)
                        next = world.Resolve(dm, impl.MethodBody) with { MethodArgs = callee.MethodArgs };
                }
                // A slot a .override filled with a method of another name
                // (B.G for A.F): a later override of that name by name may or
                // may not take A.F over too (PreserveBaseOverrides).
                if (next is null && current.Key != callee.Key && MethodName(current.Key) != name
                    && world.ByKey(World.Key(chain[i], MethodName(current.Key), current.Sig)) is { } renamed
                    && (renamed.M.R.GetMethodDefinition(renamed.H).Attributes & MethodAttributes.Virtual) != 0)
                    throw new Unsupported($"which method a virtual call to {Short(callee.Key)} on a {type} runs (a renamed override)");
                // An override by name has the signature of the method it
                // overrides, return type and all.
                if (next is null && !hidden && world.ByKey(World.Key(chain[i], name, current.Sig)) is { } own)
                {
                    var attrs = own.M.R.GetMethodDefinition(own.H).Attributes;
                    if ((attrs & MethodAttributes.Virtual) == 0)
                        continue;
                    if ((attrs & MethodAttributes.NewSlot) != 0)
                    {
                        hidden = true;
                        continue;
                    }
                    next = new(own, own.Key, [], callee.MethodArgs, current.Sig, true);
                }
                if (next is not null)
                    current = next;
            }
            return current;
        }
        // An interface's method: the nearest class (from `type` up) that
        // lists the interface maps it, to its explicit implementation or to
        // its (or a base's) virtual method of that name. A class below that
        // reaches the method through its slot: an override takes it over, a
        // `new virtual` method doesn't, as above.
        for (string? t = OpenName(type); t is not null;)
        {
            if (!world.Types.TryGetValue(t, out var d) || d is not var (dm, dh))
                break;
            var td = dm.R.GetTypeDefinition(dh);
            foreach (var ih in td.GetMethodImplementations())
            {
                var impl = dm.R.GetMethodImplementation(ih);
                if (world.ResolveMethod(dm, impl.MethodDeclaration).Key == callee.Key)
                    return Slot(world.Resolve(dm, impl.MethodBody) with { MethodArgs = callee.MethodArgs });
            }
            if (td.GetInterfaceImplementations().Any(ii => dm.TypeName(dm.R.GetInterfaceImplementation(ii).Interface) == declared))
            {
                for (string? b = t; b is not null;)
                {
                    if (!world.Types.TryGetValue(b, out var bd) || bd is not var (bm, bh))
                        break;
                    if (bm.R.GetTypeDefinition(bh).GetGenericParameters().Count > 0
                        && bm.R.GetTypeDefinition(bh).GetMethods().Any(mh => bm.R.GetString(bm.R.GetMethodDefinition(mh).Name) == name))
                        throw new Unsupported($"which method a virtual call to {Short(callee.Key)} on a {type} runs (a generic base declares {name})");
                    // A base's own mapping: its explicit implementation first.
                    if (b != t)
                        foreach (var ih in bm.R.GetTypeDefinition(bh).GetMethodImplementations())
                        {
                            var impl = bm.R.GetMethodImplementation(ih);
                            if (world.ResolveMethod(bm, impl.MethodDeclaration).Key == callee.Key)
                                return Slot(world.Resolve(bm, impl.MethodBody) with { MethodArgs = callee.MethodArgs });
                        }
                    // Implicitly, only a public virtual method implements it
                    // (a non-public one hides nothing from the interface).
                    if (world.ByKey(World.Key(b, name, callee.Sig)) is { } own
                        && (own.M.R.GetMethodDefinition(own.H).Attributes & (MethodAttributes.Virtual | MethodAttributes.MemberAccessMask)) == (MethodAttributes.Virtual | MethodAttributes.Public))
                        return Slot(new(own, own.Key, [], callee.MethodArgs, callee.Sig, true));
                    var bb = bm.R.GetTypeDefinition(bh).BaseType;
                    b = bb.IsNil ? null : OpenName(bm.TypeName(bb));
                }
                // None by name: a base's explicit implementation maps it.
            }
            t = td.BaseType.IsNil ? null : OpenName(dm.TypeName(td.BaseType));
        }
        throw new Unsupported($"which method a virtual call to {Short(callee.Key)} on a {type} runs");

        // The method found runs unless a class below overrides its slot.
        Callee Slot(Callee found)
            => found.Def is null ? throw new Unsupported($"which method a virtual call to {Short(callee.Key)} on a {type} runs")
             : found.Key[..found.Key.IndexOf("::", StringComparison.Ordinal)] == type
               || (found.Def.M.R.GetMethodDefinition(found.Def.H).Attributes & MethodAttributes.Final) != 0
                ? found : Override(found, type);
    }

    // A string literal: its UTF-16 code units in memory of their own.
    Val StringConstant(Module m, int token) => LiteralString(m.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(token))));

    readonly Dictionary<string, Val> _strings = new();
    Val LiteralString(string text)
    {
        if (_strings.TryGetValue(text, out Val? v))
            return v;
        _regions.Add(new($"\"{(text.Length > 20 ? text[..20] + "..." : text)}\"", Smt.Const(TextMemory.Bytes(text.Length), 64)));
        int region = _regions.Count - 1;
        _texts[region] = text;
        _stringMem.Add(region);
        string body = "#x00";
        for (int i = text.Length - 1; i >= 0; i--)
        {
            body = $"(ite (= a (_ bv{TextMemory.Offset(i, false)} 64)) (_ bv{TextMemory.Octet(text[i], false)} 8) {body})";
            if (text[i] > 0xFF)
                body = $"(ite (= a (_ bv{TextMemory.Offset(i, true)} 64)) (_ bv{TextMemory.Octet(text[i], true)} 8) {body})";
        }
        _constantMem[region] = _s.MemFn(body);
        v = new("string", 0, null, Span: new(region, Smt.Const(0, 64), Smt.Const((ulong)text.Length, 32), 2));
        _strings[text] = v;
        return v;
    }

    // Memory that never changes (string literals), in every state.
    readonly Dictionary<int, string> _constantMem = new();
    // The regions that are strings (a literal's, StringOf's, Concat's): of
    // the memory that never changes, the part no one can take the address of.
    readonly HashSet<int> _stringMem = new();

    // A string by its id (32 bits, 0 for null): str_len(id) chars, its bytes
    // str_byte(id, at). A string input is one, and so is what a field holds:
    // the field holds the id. Strings never change, so the memory of one is
    // the same in every state (_constantMem).
    bool _stringFns;
    void StringFns()
    {
        if (!_stringFns)
            // A string's text is its class's (SameText).
            _s.Defs.Append("(declare-fun str_cls ((_ BitVec 32)) (_ BitVec 32))\n(declare-fun cls_len ((_ BitVec 32)) (_ BitVec 32))\n"
                + "(declare-fun cls_byte ((_ BitVec 32) (_ BitVec 64)) (_ BitVec 8))\n"
                + "(define-fun str_len ((s (_ BitVec 32))) (_ BitVec 32) (cls_len (str_cls s)))\n"
                + "(define-fun str_byte ((s (_ BitVec 32)) (a (_ BitVec 64))) (_ BitVec 8) (cls_byte (str_cls s) a))\n");
        _stringFns = true;
    }
    readonly Dictionary<string, Val> _stringsOf = new();
    Val StringOf(Val id) => StringOf(id, resource: false);
    Val StringOf(Val id, bool resource)
    {
        if (id.K == 0)
            return new("null", 0, null);
        if (_stringsOf.TryGetValue(id.Smt, out Val? known))
            return known;
        StringFns();
        Val len = _s.Name($"(str_len {id.Smt})", 32);
        // Within a predicate the id can depend on the bound index.
        // Put the bound in its length expression so OverIndex carries it
        // to each instance. Real lengths always take the first branch.
        if (resource || _indices.Count != 0)
        {
            Val max = Smt.Const(StorageLimits.MaxStringLength, 32);
            len = _s.Ite(_s.Compare("bvule", len, max), len, max);
        }
        else
        {
            _s.Defs.Append($"(assert (bvule (str_len {id.Smt}) (_ bv{StorageLimits.MaxStringLength} 32)))\n");
            if (nativeWidth < 64)
                _s.Defs.Append($"(assert (bvult (bvmul ((_ zero_extend 32) (str_len {id.Smt})) (_ bv2 64)) (_ bv{1UL << nativeWidth} 64)))\n");
        }
        Val size = _s.Binary("bvmul", _s.Resize(len, 64, false), Smt.Const(2, 64));
        _regions.Add(new($"string {id.Smt}", size));
        int region = _regions.Count - 1;
        _constantMem[region] = _s.MemFn($"(str_byte {id.Smt} a)");
        _stringMem.Add(region);
        Cond isNull = _s.Compare("=", id, Smt.Const(0, 32));
        Val v = new("string", 0, null, Span: new(region, Smt.Const(0, 64), len, 2, id), Null: resource || isNull.K == false ? null : isNull);
        _stringsOf[id.Smt] = v;
        return v;
    }

    // A string's id: its own, 0 for null, a literal's (made when first
    // asked: its length and text); null for anything else (a string made
    // here, which has none, or part of one).
    Val? StringIdOf(Val v)
    {
        if (v.IsNullLiteral)
            return Smt.Const(0, 32);
        if (v.Span is not { ElemBytes: 2 } sp)
            return null;
        // Null as its Null says (one met with null at a join keeps the
        // other's span), else its own.
        Val Or0(Val own) => v.Null is { K: not false } n ? _s.Ite(n, Smt.Const(0, 32), own) : own;
        if (sp.Id is not null)
            return Or0(sp.Id);
        // A made string stored already: the id it got (its facts said on
        // each path that stores it, StringIdToStore).
        if (_madeIds.TryGetValue(sp, out var made))
            return Or0(made.Id);
        if (!_texts.TryGetValue(sp.Mem, out string? text) || sp.Start.K != 0 || sp.Length.K != (ulong)text.Length)
            return null;
        if (_machine != null && text.Length > 256)
            throw new Unsupported("[StateMachine] cannot preserve the full text of a long string literal");
        if (_literalIds.TryGetValue(text, out Val? id))
            return Or0(id);
        StringFns();
        id = _s.Fresh("strlit" + _literalIds.Count, 32);
        var facts = new StringBuilder($"(not (= {id.Smt} (_ bv0 32))) (= (str_len {id.Smt}) (_ bv{text.Length} 32))");
        // (Its first 256 chars: a long literal's rest is any, which only
        // weakens what is known.)
        for (int i = 0; i < TextMemory.Prefix(text.Length, 256); i++)
            facts.Append($" (= (str_byte {id.Smt} (_ bv{TextMemory.Offset(i, false)} 64)) (_ bv{TextMemory.Octet(text[i], false)} 8)) (= (str_byte {id.Smt} (_ bv{TextMemory.Offset(i, true)} 64)) (_ bv{TextMemory.Octet(text[i], true)} 8))");
        _s.Defs.Append($"(assert (and {facts}))\n");
        return Or0(_literalIds[text] = id);
    }
    // (One per text: literals are interned.)
    readonly Dictionary<string, Val> _literalIds = new();

    // A later store creates an id lazily. Other branches can use that
    // same id at a join, even if they never executed the store. Remember
    // the successful construction path, after range and length checks.
    readonly Dictionary<SpanV, Cond> _madeOn = new(ReferenceEqualityComparer.Instance);
    Val MadeString(SpanV span, Cond path)
    {
        _madeOn.Add(span, path);
        return new("string", 0, null, Span: span);
    }

    // The id kept for a string stored in a field. One made here (Concat,
    // Substring) gets an id of its own: its length, and its chars when there
    // are few (its text is otherwise any, read back); guarded by construction
    // or by a live store when no construction path is known.
    // (By reference: two Substrings alike are two strings.)
    readonly Dictionary<SpanV, (Val Id, string Facts)> _madeIds = new(ReferenceEqualityComparer.Instance);
    Val StringIdToStore(Val v, Cond path)
    {
        // (One made and stored before: its facts said on this path too.)
        if ((v.Span is not { } maybeMade || !_madeIds.ContainsKey(maybeMade)) && StringIdOf(v) is { } known)
            return known;
        if (v.Span is not { ElemBytes: 2 } sp || !_stringMem.Contains(sp.Mem))
            throw new Unsupported(v.Smt == "mixed" ? "a string field set to one of two strings" : "a string field set to something not a string");
        // A workflow may later report the stored text as concrete evidence.
        // Prove the bound on each store path, including reuse of a cached ID.
        // Never assume a size limit on an input to make a proof succeed.
        const int symbolicChars = 16;
        if (_machine != null && sp.Length.K is not (<= 64))
        {
            var live = _s.And(path, _s.Not(Smt.NullOf(v)));
            var tooLong = _s.Compare("bvugt", sp.Length, Smt.Const(symbolicChars, sp.Length.Width));
            if (Answer(_s.And(live, tooLong)) != "unsat")
                throw new Unsupported("[StateMachine] cannot preserve the full contents of a computed string");
        }
        // (One string stored twice is one id; its facts said on each path.)
        if (!_madeIds.TryGetValue(sp, out var made))
        {
            StringFns();
            Val id = _s.Fresh("strmade" + _madeIds.Count, 32);
            var facts = new StringBuilder($"(not (= {id.Smt} (_ bv0 32))) (= (str_len {id.Smt}) {sp.Length.Smt})");
            ulong end = sp.Length.K is ulong n ? TextMemory.StoredBytes(n) : _machine != null ? 2UL * symbolicChars : 0UL;
            for (ulong k = 0; k < end; k++)
            {
                var b = LoadMem(ImmutableDictionary<int, string>.Empty, new(sp.Mem, _s.Binary("bvadd", sp.Start, Smt.Const(k, 64))), 1);
                string same = $"(= (str_byte {id.Smt} (_ bv{k} 64)) {b.Smt})";
                facts.Append(sp.Length.K != null ? $" {same}" : $" (=> (bvugt {sp.Length.Smt} (_ bv{k / 2} {sp.Length.Width})) {same})");
            }
            _madeIds[sp] = made = (id, facts.ToString());
            if (_madeOn.TryGetValue(sp, out var created))
                _s.Defs.Append($"(assert (=> {created.Smt} (and {made.Facts})))\n");
        }
        // (Not where it is null: a made string met with null at a join
        // keeps its span, whose memory says nothing there.)
        Cond isNull = Smt.NullOf(v);
        string where = isNull.K == false ? path.Smt : $"(and {path.Smt} (not {isNull.Smt}))";
        _s.Defs.Append($"(assert (=> {where} (and {made.Facts})))\n");
        return isNull.K == false ? made.Id : _s.Ite(isNull, Smt.Const(0, 32), made.Id);
    }

    string? _zeroMem;
    string ZeroMem() => _zeroMem ??= _s.MemFn("#x00");

    // A region's contents before anything stores to it.
    string Initial(int region) => _constantMem.TryGetValue(region, out string? m) || _poolMem.TryGetValue(region, out m) ? m : ZeroMem();

    // The instance fields a method stores to (stfld, or ldflda: its address
    // may be written through), "Type::field".
    // With `existing`, leave out `field = new T(..)`.
    public static List<string> StoredFields(Module m, BlobReader il, bool existing = false)
    {
        var found = new List<string>();
        var last = ILOpCode.Nop;
        while (il.RemainingBytes > 0)
        {
            int op = il.ReadByte();
            if (op == 0xFE)
                op = 0xFE00 | il.ReadByte();
            var code = (ILOpCode)op;
            if (InstructionEffects.FieldMutation((int)code))
            {
                int token = il.ReadInt32();
                if ((code != ILOpCode.Ldflda || !ReadsTicks(m, token, il)) &&
                    (!existing || code != ILOpCode.Stfld || last != ILOpCode.Newobj))
                    found.Add(FieldName(m, token));
            }
            else if (code == ILOpCode.Switch)
            {
                IlDecoder.SkipSwitch(ref il);
            }
            else
                il.Offset += code is ILOpCode.Ldarga_s or ILOpCode.Ldloca_s ? 1 : code is ILOpCode.Ldarga or ILOpCode.Ldloca ? 2 : OperandSize(code);
            last = code;
        }
        return found;
    }

    // The type arguments of the Unsafe and MemoryMarshal methods it calls
    // (or takes the address of). Also record stack addresses converted
    // to pointers: in optimized IL there may be no pointer signature.
    public static List<string> Reinterpreted(Module m, BlobReader il, string owner,
        MethodSignature<string> sig, ImmutableArray<string> locals, HashSet<string> pointers)
    {
        static bool ConvertsAddress(BlobReader next) =>
            next.RemainingBytes > 0 && (ILOpCode)next.ReadByte() is ILOpCode.Conv_u or ILOpCode.Conv_i;

        var found = new List<string>();
        while (il.RemainingBytes > 0)
        {
            int op = il.ReadByte();
            if (op == 0xFE)
                op = 0xFE00 | il.ReadByte();
            var code = (ILOpCode)op;
            if (InstructionEffects.ReferencesMethod((int)code))
            {
                var t = MetadataTokens.EntityHandle(il.ReadInt32());
                string name = CalleeName(m, t);
                if (t.Kind == HandleKind.MethodSpecification
                    && (name.StartsWith("System.Runtime.CompilerServices.Unsafe::", StringComparison.Ordinal)
                        || name.StartsWith("System.Runtime.InteropServices.MemoryMarshal::", StringComparison.Ordinal)))
                    found.AddRange(m.R.GetMethodSpecification((MethodSpecificationHandle)t).DecodeSignature(new TypeText(m), null));
            }
            else if (InstructionEffects.SlotAddress((int)code))
            {
                bool arg = code is ILOpCode.Ldarga_s or ILOpCode.Ldarga;
                int index = OperandSize(code) == 1 ? il.ReadByte() : il.ReadUInt16();
                if (!ConvertsAddress(il))
                    continue;
                if (arg && sig.Header.IsInstance)
                {
                    if (index == 0)
                    {
                        pointers.Add(owner);
                        continue;
                    }
                    index--;
                }
                var slots = arg ? sig.ParameterTypes : locals;
                if ((uint)index < (uint)slots.Length)
                    pointers.Add(slots[index]);
            }
            else if (InstructionEffects.InteriorAddress((int)code))
            {
                int token = il.ReadInt32();
                if (ConvertsAddress(il))
                    pointers.Add(code == ILOpCode.Ldelema ? m.TypeName(MetadataTokens.EntityHandle(token)) : FieldTypeOf(m, token) ?? throw new Unsupported("unknown pointer type"));
            }
            else if (code == ILOpCode.Switch)
            {
                IlDecoder.SkipSwitch(ref il);
            }
            else
                il.Offset += OperandSize(code);
        }
        return found;
    }

    // The classes a method makes with newobj.
    public static List<string> Made(Module m, BlobReader il, TypeDefinitionHandle owner = default)
    {
        var found = new List<string>();
        while (il.RemainingBytes > 0)
        {
            int op = il.ReadByte();
            if (op == 0xFE)
                op = 0xFE00 | il.ReadByte();
            var code = (ILOpCode)op;
            if (code == ILOpCode.Newobj)
            {
                var h = MetadataTokens.EntityHandle(il.ReadInt32());
                if (h.Kind == HandleKind.MethodDefinition)
                    found.Add(m.TypeName(m.R.GetMethodDefinition((MethodDefinitionHandle)h).GetDeclaringType()));
                else if (h.Kind == HandleKind.MemberReference)
                    found.Add(m.TypeName(m.R.GetMemberReference((MemberReferenceHandle)h).Parent));
            }
            // object.MemberwiseClone makes a copy without newobj: of the
            // caller's type or one nested in or around it (protected).
            else if (code is ILOpCode.Call or ILOpCode.Callvirt)
            {
                var h = MetadataTokens.EntityHandle(il.ReadInt32());
                string? callee = h.Kind == HandleKind.MemberReference ? m.R.GetString(m.R.GetMemberReference((MemberReferenceHandle)h).Name)
                    : h.Kind == HandleKind.MethodDefinition ? m.R.GetString(m.R.GetMethodDefinition((MethodDefinitionHandle)h).Name) : null;
                if (callee == "MemberwiseClone" && !owner.IsNil)
                {
                    var outer = owner;
                    while (!m.R.GetTypeDefinition(outer).GetDeclaringType().IsNil)
                        outer = m.R.GetTypeDefinition(outer).GetDeclaringType();
                    var stack = new Stack<TypeDefinitionHandle>([outer]);
                    while (stack.Count > 0)
                    {
                        var t = stack.Pop();
                        found.Add(m.TypeName(t));
                        foreach (var n in m.R.GetTypeDefinition(t).GetNestedTypes())
                            stack.Push(n);
                    }
                }
            }
            else if (code == ILOpCode.Switch)
            {
                IlDecoder.SkipSwitch(ref il);
            }
            else
                il.Offset += code is ILOpCode.Ldarga_s or ILOpCode.Ldloca_s ? 1 : code is ILOpCode.Ldarga or ILOpCode.Ldloca ? 2 : OperandSize(code);
        }
        return found;
    }

    // The static fields a method may store to: by stsfld, or through their
    // address (ldsflda), unless the next instruction only reads through it
    // (ldind, ldobj, Volatile.Read). "Type::field", as FieldName gives it.
    public static List<(string Field, int Load, int Store)> StoredStatics(Module m, BlobReader il)
    {
        // Remember the preceding ldsfld so cache validation can compare
        // initializer bytes starting at a known instruction boundary.
        var found = new List<(string, int, int)>();
        int load = -1;
        while (il.RemainingBytes > 0)
        {
            int op = il.ReadByte();
            if (op == 0xFE)
                op = 0xFE00 | il.ReadByte();
            var code = (ILOpCode)op;
            if (code == ILOpCode.Ldsfld)
            {
                load = il.Offset - 1;
                il.ReadInt32();
            }
            else if (code == ILOpCode.Stsfld)
            {
                int store = il.Offset - 1;
                found.Add((FieldName(m, il.ReadInt32()), load, store));
                load = -1;
            }
            else if (code == ILOpCode.Ldsflda)
            {
                int token = il.ReadInt32();
                string field = FieldName(m, token);
                var rest = il;
                if (MetadataTokens.EntityHandle(token) is { Kind: HandleKind.FieldDefinition } data &&
                    (m.R.GetFieldDefinition((FieldDefinitionHandle)data).Attributes & FieldAttributes.HasFieldRVA) != 0 &&
                    LiteralSpanConstructor(m, ref rest, out _)) continue;
                if (!OnlyReads(m, il))
                    found.Add((field, -1, -1));
            }
            else if (code == ILOpCode.Switch)
            {
                IlDecoder.SkipSwitch(ref il);
            }
            else
                il.Offset += code is ILOpCode.Ldarga_s or ILOpCode.Ldloca_s ? 1 : code is ILOpCode.Ldarga or ILOpCode.Ldloca ? 2 : OperandSize(code);
        }
        return found;
    }

    // Whether the instruction at il only reads through the address before it.
    static bool OnlyReads(Module m, BlobReader il)
    {
        if (il.RemainingBytes == 0)
            return false;
        var code = (ILOpCode)il.ReadByte();
        if (InstructionEffects.ReadsThroughPointer((int)code))
            return true;
        if (code != ILOpCode.Call || il.RemainingBytes < 4)
            return false;
        return FrameworkVolatileRead(m, MetadataTokens.EntityHandle(il.ReadInt32()));
    }

    // Check the reference itself, even when its assembly was not supplied.
    // A local or third-party Read can store through the address it receives.
    static bool FrameworkVolatileRead(Module m, EntityHandle h) =>
        FrameworkStaticMember(m, h, "System.Threading.Volatile", "Read", "System.Threading");

    static bool FrameworkStaticMember(Module m, EntityHandle h, string type, string method, string facade)
    {
        if (h.Kind == HandleKind.MethodSpecification)
            h = m.R.GetMethodSpecification((MethodSpecificationHandle)h).Method;
        if (h.Kind != HandleKind.MemberReference) return false;
        var member = m.R.GetMemberReference((MemberReferenceHandle)h);
        if (member.Parent.Kind != HandleKind.TypeReference || !m.R.StringComparer.Equals(member.Name, method)
            || m.TypeName(member.Parent) != type) return false;
        return FrameworkTypeReference(m, member.Parent, facade);
    }

    static bool FrameworkTypeReference(Module m, EntityHandle scope, string facade)
    {
        while (scope.Kind == HandleKind.TypeReference)
            scope = m.R.GetTypeReference((TypeReferenceHandle)scope).ResolutionScope;
        if (scope.Kind != HandleKind.AssemblyReference) return false;
        var assembly = m.R.GetAssemblyReference((AssemblyReferenceHandle)scope);
        string name = m.R.GetString(assembly.Name);
        string token = Convert.ToHexString(assembly.GetAssemblyName().GetPublicKeyToken() ?? []);
        return assembly.Culture.IsNil && (name == facade ? token == (facade == "System.Runtime.Intrinsics" ? "CC7B13FFCD2DDD51" : "B03F5F7F11D50A3A")
            : FrameworkReference(name, token));
    }

    // The class C# makes for a lambda's captured variables (<>c__DisplayClass),
    // or F# for a lambda (first@6: no name of the user's has an @).
    static bool IsClosureType(string key)
    {
        int end = key.IndexOf("::", StringComparison.Ordinal);
        string type = end >= 0 ? key[..end] : key;
        if (World.GenericArgsAt(type) is >= 0 and int lt)
            type = type[..lt];
        string own = type[(type.LastIndexOf('/') + 1)..];
        return own.StartsWith("<>c__DisplayClass", StringComparison.Ordinal) || own.Contains('@');
    }

    // A closure's constructor as the compilers write it: its base's (Object's,
    // or F#'s FSharpFunc's) and stores of its arguments into its own fields,
    // nothing else. An F# object expression (also named x@line) whose base
    // does more isn't one.
    readonly Dictionary<MethodRef, bool> _plainFieldCtor = new();
    // A closure type the prover models as a Closure value: a compiler's
    // closure (IsClosureType) whose every constructor is plain. Others
    // (an F# object expression, a seq state machine) are ordinary objects.
    readonly Dictionary<string, bool> _closureModelled = new();
    bool ClosureModelled(string type)
    {
        if (!IsClosureType(type))
            return false;
        if (_closureModelled.TryGetValue(type, out bool known))
            return known;
        bool all = false;
        if (world.Types.TryGetValue(OpenName(type), out var def) && def is var (dm, dh))
        {
            all = true;
            foreach (var ch in dm.R.GetTypeDefinition(dh).GetMethods())
                if (dm.R.GetString(dm.R.GetMethodDefinition(ch).Name) == ".ctor" && !PlainFieldCtor(new MethodRef(dm, ch, type + "::.ctor")))
                    all = false;
        }
        return _closureModelled[type] = all;
    }

    bool PlainFieldCtor(MethodRef ctor, int start = 0)
    {
        if (start == 0 && _plainFieldCtor.TryGetValue(ctor, out bool known))
            return known;
        Module m = ctor.M;
        var md = m.R.GetMethodDefinition(ctor.H);
        string own = m.TypeName(md.GetDeclaringType());
        bool plain = md.RelativeVirtualAddress != 0;
        var il = plain ? m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader() : default;
        if (plain) il.Offset = start;
        while (plain && il.RemainingBytes > 0)
        {
            var code = (ILOpCode)il.ReadByte();
            switch (code)
            {
                case ILOpCode.Nop or ILOpCode.Ret or ILOpCode.Ldarg_0 or ILOpCode.Ldarg_1 or ILOpCode.Ldarg_2 or ILOpCode.Ldarg_3:
                    break;
                case ILOpCode.Ldarg_s:
                    il.ReadByte();
                    break;
                case ILOpCode.Stfld:
                    string f = FieldName(m, il.ReadInt32());
                    plain = f.StartsWith(own + "::", StringComparison.Ordinal);
                    break;
                case ILOpCode.Call:
                    var baseCall = world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()));
                    plain = baseCall.Key == "System.Object::.ctor()Void" || FunctionBaseCtor(baseCall);
                    break;
                default:
                    plain = false;
                    break;
            }
        }
        if (start == 0) _plainFieldCtor[ctor] = plain;
        return plain;
    }

    // An invariant alone is a weak summary of a fresh object. Keep
    // direct field initializers when there is no explicit postcondition.
    bool FieldInitializer(MethodRef ctor)
    {
        if (!IsCtor(ctor) || !Contracts(ctor).Has || PreservedInvariant(ctor) == null ||
            TrustedContract(ctor) || ctor.M.ShimTarget != null || _opaqueTargets.Contains(ctor) ||
            OpaqueHelper(ctor) || ctor.M.HasAttribute(ctor.H, "MustThrowAttribute") ||
            ctor.M.HasAttribute(ctor.H, "ThrowsAttribute")) return false;
        int end = Contracts(ctor).BlockEnd;
        if (!PlainFieldCtor(ctor, end)) return false;
        if (end == 0) return true;
        var md = ctor.M.R.GetMethodDefinition(ctor.H);
        var il = ctor.M.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
        return Calls(ctor.M, il).All(site => site.Target?.Key == "System.Object::.ctor()Void" ||
            ClauseOf(site.Target) == "Requires");
    }

    // "Type::field" for a field token, defined here or referenced.
    public static string FieldName(Module m, int token)
    {
        var h = MetadataTokens.EntityHandle(token);
        if (h.Kind == HandleKind.FieldDefinition)
        {
            var fd = m.R.GetFieldDefinition((FieldDefinitionHandle)h);
            return m.TypeName(fd.GetDeclaringType()) + "::" + m.R.GetString(fd.Name);
        }
        if (h.Kind == HandleKind.MemberReference)
        {
            var mr = m.R.GetMemberReference((MemberReferenceHandle)h);
            return m.TypeName(mr.Parent) + "::" + m.R.GetString(mr.Name);
        }
        return "?";
    }

    // A static field no method stores to: its default value, zero. Its
    // address points into memory of its own, zero too.
    readonly Dictionary<(Module, int), int> _staticRegions = new();

    // A verified F# file initializer can be the field's only writer.
    bool MayWriteStatic(Module m, TypeDefinitionHandle owner, string name) =>
        world.StoredStatics.Contains(name) && !(UnionFile(m, owner) is { File: var file }
            && world.SoleStaticWriter.GetValueOrDefault(name) == (m, file.H)
            && Statics(m, owner)?.ContainsKey(name) == true);

    Slot StaticField(Module m, int token, out string name, out Dictionary<string, Val> values)
    {
        var h = MetadataTokens.EntityHandle(token);
        if (h.Kind == HandleKind.MemberReference && NullWriterField(m, token) is var (core, field))
            return StaticField(core, MetadataTokens.GetToken(field), out name, out values);
        if (h.Kind != HandleKind.FieldDefinition)
            throw new Unsupported("a static field of another assembly");
        var fd = m.R.GetFieldDefinition((FieldDefinitionHandle)h);
        name = FieldName(m, token);
        // Require a safe initializer before interpreting the field value.
        values = Statics(m, fd.GetDeclaringType()) ?? throw StaticInitializationError(m, fd.GetDeclaringType());
        if (values.GetValueOrDefault(name) == StartupCollection)
            throw new Unsupported("reading a collection initialized in F# startup code: " + name);
        if (MayWriteStatic(m, fd.GetDeclaringType(), name))
            throw new Unsupported("static field " + name + ", which a method may set");
        // Only the assemblies read are searched for stores: one that isn't
        // readonly and that code outside them can reach may be set there.
        if ((fd.Attributes & FieldAttributes.InitOnly) == 0 && SettableOutside(m, fd))
            throw new Unsupported("static field " + name + ", which another assembly may set");
        // Data the binary carries (a table): not zero.
        if ((fd.Attributes & FieldAttributes.HasFieldRVA) != 0)
            throw new Unsupported("static field " + name + ", which has initial data");
        return SlotOf(fd.DecodeSignature(new TypeText(m), null));
    }

    // A type and every type it is nested in public (or protected).
    static bool SeenOutside(Module m, TypeDefinitionHandle type)
    {
        for (var th = type; !th.IsNil; th = m.R.GetTypeDefinition(th).GetDeclaringType())
        {
            var vis = m.R.GetTypeDefinition(th).Attributes & TypeAttributes.VisibilityMask;
            if (vis is not (TypeAttributes.Public or TypeAttributes.NestedPublic or TypeAttributes.NestedFamily or TypeAttributes.NestedFamORAssem))
                return false;
        }
        return true;
    }

    // The object a compiler keeps for a type's lambdas (C#'s <>c, made in
    // its own static constructor; an F# closure's @_instance): no fields,
    // and no code but that constructor makes one, so it is no input's.
    static bool FunctionCache(Module m, TypeDefinitionHandle cctorType, string type)
    {
        var td = m.R.GetTypeDefinition(cctorType);
        string name = m.R.GetString(td.Name);
        return type == m.TypeName(cctorType) && (name == "<>c" || name.Contains('@'))
            && !td.GetFields().Any(fh => (m.R.GetFieldDefinition(fh).Attributes & FieldAttributes.Static) == 0);
    }

    // Whether code in an assembly not read can store to the field: it is
    // public or protected in a type seen from outside, or internal with a
    // friend not read.
    bool SettableOutside(Module m, FieldDefinition fd)
    {
        var access = fd.Attributes & FieldAttributes.FieldAccessMask;
        if (access == FieldAttributes.Private)
            return false;
        // InternalsVisibleTo still cannot expose a private nested type,
        // including Roslyn's generated delegate cache.
        if (!FriendsRead(m))
        {
            for (var type = fd.GetDeclaringType(); !type.IsNil; type = m.R.GetTypeDefinition(type).GetDeclaringType())
                if ((m.R.GetTypeDefinition(type).Attributes & TypeAttributes.VisibilityMask) == TypeAttributes.NestedPrivate)
                    return false;
            return true;
        }
        return access is FieldAttributes.Public or FieldAttributes.Family or FieldAttributes.FamORAssem
            && SeenOutside(m, fd.GetDeclaringType());
    }

    // A static constructor that only stores numbers and new objects in its
    // own type's static fields (F#'s for a union: one object per case
    // without fields) can't fail, and what it stores is known: it runs here
    // once, before the spec. Its objects are there before the spec ran.
    // The static fields' values by name, empty for a type without one, null
    // for a static constructor that does anything else.
    readonly Dictionary<(Module, TypeDefinitionHandle), Dictionary<string, Val>?> _statics = new();
    // The objects static constructors made (Statics).
    readonly HashSet<int> _staticObjects = new();

    // Whether x may be one of the objects a static constructor made, that y
    // is too, though modelled apart: y an object of an open type (an input,
    // or one met in a field) that the singleton's type can be.
    bool MayBeSingleton(Val x, Val y)
        => ObjectRegions(x).Any(s => _staticObjects.Contains(s)
            && ObjectRegions(y).Any(k => k != s && !_staticObjects.Contains(k) && _regions[k] is { IsObject: true, Fields: { } layout }
                && !(_otherWriters.Contains(k) && _regions[s].Fields?.Type == TextWriterType + "/NullTextWriter")
                && (!_regions[k].Exact || Singletons(layout.Type) is null) && IsA(_regions[s].RequireLayout().Type, layout.Type) != false));
    Dictionary<string, Val>? Statics(Module m, TypeDefinitionHandle th)
    {
        if (_statics.TryGetValue((m, th), out var known))
            return known;
        // One it gave up on partway made no objects: those it modelled so
        // far are no field's or input's.
        var made = new List<int>();
        // Run in a context of its own: what fails in it makes the type
        // unread (null), not a doubt of a replay or a failure of the spec.
        int quiet = _quiet, constructing = _constructing, doubts = _quietDoubts, obligations = _obligations.Count, regions = _regions.Count;
        _quiet = 0;
        _constructing = 0;
        Dictionary<string, Val>? values;
        // Lazy type initialization has its own context. Its writes to
        // newly initialized data do not belong to the triggering method.
        var frames = _frames;
        var purity = _purity;
        // A failed initializer makes the static value unavailable. The
        // caller's handlers must only see exceptions from the later use.
        var handler = _catchSite;
        _catchSite = null;
        if (purity != null) _frames = new();
        _purity = null;
        try { values = StaticsRun(m, th, made); }
        finally
        {
            _catchSite = handler;
            _frames = frames;
            _purity = purity;
            // Each check it made must hold for certain.
            bool failed = _quietDoubts != doubts
                || _obligations.Skip(obligations).Any(o => o.Prop.K != true && Feasible(_s.And(o.Path, _s.Not(o.Prop))));
            if (_obligations.Count > obligations)
                _obligations.RemoveRange(obligations, _obligations.Count - obligations);
            _quiet = quiet;
            _constructing = constructing;
            _quietDoubts = doubts;
            if (failed)
                _statics[(m, th)] = null;
        }
        values = _statics[(m, th)];
        if (values is null)
        {
            foreach (int k in made)
            {
                _staticObjects.Remove(k);
                _regions[k] = _regions[k] with { PreExisting = false, IsObject = false };
            }
            // So are those the constructors it replayed made: no one's.
            for (int k = regions; k < _regions.Count; k++)
                if (!_staticObjects.Contains(k))
                    _regions[k] = _regions[k] with { IsObject = false };
        }
        return values;
    }

    Dictionary<string, Val>? StaticsRun(Module m, TypeDefinitionHandle th, List<int> made)
    {
        var td = m.R.GetTypeDefinition(th);
        var cctor = td.GetMethods().FirstOrDefault(c => m.R.GetString(m.R.GetMethodDefinition(c).Name) == ".cctor");
        if (cctor.IsNil)
            return _statics[(m, th)] = new();
        // While it runs, code it calls sees the fields set so far, as the
        // runtime's does.
        string own = m.TypeName(th) + "::";
        var values = new Dictionary<string, Val>();
        _statics[(m, th)] = values;
        var stack = new List<Val>();
        // Invariants of the objects it made, checked once every field is set
        // (one may read another case's field).
        var pending = new List<(MethodRef Invariant, Val Obj, ImmutableDictionary<int, string> Mem, string Type)>();
        var cmd = m.R.GetMethodDefinition(cctor);
        var body = m.Pe.GetMethodBody(cmd.RelativeVirtualAddress);
        var il = body.GetILReader();
        bool fileBody = false;
        bool fsharpStartup = m.IsFSharp && own.StartsWith("<StartupCode$", StringComparison.Ordinal);
        try
        {
            var writer = own == TextWriterType + "::" ? TextWriterStartup(m, cctor, body) : null;
            if (writer != null) values[own + "s_coreNewLine"] = NullLiteral;
            // A module containing only the generated init@ trigger is safe
            // exactly when its file initializer is safe. Do not import the
            // file's fields into the module or skip any other module code.
            if (m.IsFSharp && !fsharpStartup && !IsSumType(m, td)
                && FileTrigger(m, th, moduleOnly: true) is { File: var startupFile })
            {
                var fileOwner = m.R.GetMethodDefinition(startupFile.H).GetDeclaringType();
                if (Statics(m, fileOwner) == null) throw StaticInitializationError(m, fileOwner);
                return values;
            }
            if (fsharpStartup && body.ExceptionRegions.Length != 0) return _statics[(m, th)] = null;
            var literals = fsharpStartup ? StartupCollections(m, th, cctor, il) : null;
            while (il.RemainingBytes > 0)
            {
                if (writer is { } newline && il.Offset == newline.Literal)
                {
                    stack.Add(TextWriterBuffer(newline.Length));
                    il.Offset = newline.Store;
                }
                if (literals != null && stack.Count == 0 && literals.TryGetValue(il.Offset, out int store))
                {
                    stack.Add(StartupCollection);
                    il.Offset = store;
                }
                int pc = il.Offset, op = il.ReadByte();
                if (op == 0xFE)
                {
                    if (il.RemainingBytes == 0) return _statics[(m, th)] = null;
                    op = 0xFE00 | il.ReadByte();
                }
                var code = (ILOpCode)op;
                switch (code)
                {
                    // Debug F# keeps a second copy in a local. No loads
                    // from these locals are accepted by this interpreter.
                    case ILOpCode.Dup when fsharpStartup && stack.Count > 0:
                        stack.Add(stack[^1]);
                        break;
                    case >= ILOpCode.Stloc_0 and <= ILOpCode.Stloc_3 or ILOpCode.Stloc_s or ILOpCode.Stloc
                        when fsharpStartup && stack.Count > 0:
                        il.Offset += OperandSize(code);
                        stack.RemoveAt(stack.Count - 1);
                        break;
                    case ILOpCode.Nop:
                        break;
                    case >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4_8:
                        stack.Add(Smt.Const(unchecked((uint)InstructionStream.ImplicitInt(op)), 32));
                        break;
                    case ILOpCode.Ldc_i4_s:
                        stack.Add(Smt.Const((ulong)(long)il.ReadSByte(), 32));
                        break;
                    case ILOpCode.Ldc_i4:
                        stack.Add(Smt.Const((ulong)(long)il.ReadInt32(), 32));
                        break;
                    case ILOpCode.Ldc_i8 when fsharpStartup:
                        stack.Add(Smt.Const(il.ReadUInt64(), 64));
                        break;
                    case ILOpCode.Conv_i8 or ILOpCode.Conv_u8 when fsharpStartup && stack.Count > 0 && stack[^1].Width == 32:
                        stack[^1] = _s.Resize(stack[^1], 64, code == ILOpCode.Conv_i8);
                        break;
                    case ILOpCode.Ldsfld when fsharpStartup:
                    {
                        int field = il.ReadInt32();
                        string name = FieldName(m, field);
                        stack.Add(TimeConstant(m, field, name) ?? throw new Unsupported("a read of " + name));
                        break;
                    }
                    case ILOpCode.Ldc_r4:
                        stack.Add(FloatBits(il.ReadUInt32(), 32));
                        break;
                    case ILOpCode.Ldc_r8:
                        stack.Add(FloatBits(il.ReadUInt64(), 64));
                        break;
                    case ILOpCode.Ldnull:
                        stack.Add(NullLiteral);
                        break;
                    case ILOpCode.Volatile:
                        break;
                    case ILOpCode.Call when fileBody || fsharpStartup:
                    case ILOpCode.Newobj:
                    {
                        var token = MetadataTokens.EntityHandle(il.ReadInt32());
                        if (fsharpStartup && StartupTime(world.Resolve(m, token), code, stack)) break;
                        if (code == ILOpCode.Call)
                        {
                            if (!fileBody) throw new Unsupported("a call " + world.Resolve(m, token).Key);
                            token = CaseConstructor(m, th, token);
                        }
                        // The lambdas' cache (C#'s <>c, whose name the keys
                        // can't hold): no fields, a constructor that only
                        // calls object's. Made, not run.
                        if (token.Kind == HandleKind.MethodDefinition
                            && m.R.GetMethodDefinition((MethodDefinitionHandle)token).GetDeclaringType() == th
                            && FunctionCache(m, th, m.TypeName(th)))
                        {
                            if (ClosureModelled(m.TypeName(th)) && PlainFieldCtor(world.Resolve(m, token).RequireDefinition()))
                            {
                                stack.Add(new("closure", 0, null, Clo: new(m.TypeName(th), 0)));
                                break;
                            }
                            Layout cl = LayoutOf(m.TypeName(th));
                            _regions.Add(new(TypeShort(m.TypeName(th)), Smt.Const((ulong)cl.Size, 64), IsObject: true, Logical: true, Fields: cl, Exact: true, PreExisting: true));
                            int cache = _regions.Count - 1;
                            made.Add(cache);
                            _constantMem[cache] = ZeroMem();
                            _staticObjects.Add(cache);
                            stack.Add(new("object", 0, null, Ref: new(cache, Smt.Const(0, 64)), Null: Cond.False));
                            break;
                        }
                        var callee = world.Resolve(m, token);
                        if (callee.Def is null || callee.TypeArgs.Length > 0)
                            return _statics[(m, th)] = null;
                        string type = callee.Key[..callee.Key.IndexOf("::", StringComparison.Ordinal)];
                        Layout l = LayoutOf(type);
                        // Union singletons, compiler caches, TextWriter.Null
                        // and stateless F# module values. MayBeSingleton guards
                        // comparisons with a possible alias.
                        // A module-level aggregate seed can be a record literal.
                        // DataDomain already checked its fields are read-only.
                        bool seed = fsharpStartup && _machine?.Aggregate != null && _machine.State.Slot.Type == type &&
                            RecordState(type) && PlainFieldCtor(callee.Def) && stack.All(v => v.IsNullLiteral || v.K != null);
                        if (l.IsValueType || writer == null && FSharpUnion(type) is null && !FunctionCache(m, th, type)
                            && !seed && !(fsharpStartup && EmptyFSharpObject(m, callee)))
                            return _statics[(m, th)] = null;
                        int n = callee.Sig.ParameterTypes.Length;
                        var args = new Val[n + 1];
                        for (int i = n; i >= 1; i--) { args[i] = stack[^1]; stack.RemoveAt(stack.Count - 1); }
                        _regions.Add(new(TypeShort(type), Smt.Const((ulong)l.Size, 64), IsObject: true, Logical: true, Fields: l, Exact: true, PreExisting: true));
                        int region = _regions.Count - 1;
                        made.Add(region);
                        args[0] = new("object", 0, null, Ref: new(region, Smt.Const(0, 64)), Null: Cond.False);
                        var rets = Run(callee.Def, args, [], Cond.True, ImmutableDictionary<int, string>.Empty.SetItem(region, ZeroMem()));
                        if (rets is not [{ Path.K: true } ret] || !ret.Mem.TryGetValue(region, out string? mem))
                            return _statics[(m, th)] = null;
                        // Objects its constructor made would be lost here.
                        if (ret.Mem.Keys.Any(k => k > region))
                            return _statics[(m, th)] = null;
                        // One of a type with an invariant (an F# union's case
                        // without fields: of a case class, or with 4 cases or
                        // more the union's own, new U(tag)) must hold it for
                        // certain: anything else may take it on trust.
                        // Asked of Z3: F#'s match on _tag needn't fold.
                        // Checked (not assumed): public cases would skip an
                        // assumption, and the check must still run.
                        if (InvariantOf(type) is { } invariant)
                            pending.Add((invariant, args[0], ret.Mem, type));
                        _constantMem[region] = mem;
                        _staticObjects.Add(region);
                        stack.Add(args[0]);
                        break;
                    }
                    case ILOpCode.Stsfld:
                    {
                        int fieldToken = il.ReadInt32();
                        string name = FieldName(m, fieldToken);
                        // Continue into the file constructor only at the
                        // verified trigger. When that file is itself being
                        // proved it will perform these stores directly.
                        if (!fileBody && UnionFile(m, th) is { File: var startup } trigger
                            && pc == trigger.Store && stack.Count == 1)
                        {
                            stack.Clear();
                            if (_execution?.Method == startup)
                                il.Offset = trigger.Return;
                            else
                            {
                                // Replay checks the final state. The initializer's
                                // own proof also checks each case at creation, when
                                // a later static field may still be uninitialized.
                                Relies.Add(startup);
                                var file = m.Pe.GetMethodBody(m.R.GetMethodDefinition(startup.H).RelativeVirtualAddress);
                                if (file.ExceptionRegions.Length != 0) return _statics[(m, th)] = null;
                                il = file.GetILReader();
                                fileBody = true;
                            }
                            break;
                        }
                        if (!name.StartsWith(own, StringComparison.Ordinal))
                            return _statics[(m, th)] = null;
                        // Set on the thread that ran it only: others see zero.
                        var fth = MetadataTokens.EntityHandle(fieldToken);
                        if (fth.Kind != HandleKind.FieldDefinition
                            || m.Has(m.R.GetFieldDefinition((FieldDefinitionHandle)fth).GetCustomAttributes(), "System.ThreadStaticAttribute"))
                            return _statics[(m, th)] = null;
                        Val v = stack[^1];
                        stack.RemoveAt(stack.Count - 1);
                        // A number is cut to the field's width, as a store does.
                        Slot fslot = SlotOf(m.R.GetFieldDefinition((FieldDefinitionHandle)fth).DecodeSignature(new TypeText(m), null));
                        if (fslot.Kind == 's' && v.Ref is null && fslot.Bits < v.Width)
                            v = _s.Resize(_s.Resize(v, fslot.Bits, false), fslot.StackWidth, fslot.Signed);
                        values[name] = v;
                        // The object's name: the field's ("_unique_Beep": Beep).
                        if (v.Ref is { } at)
                        {
                            string field = name[own.Length..];
                            _regions[at.Mem] = _regions[at.Mem] with { Name = field.StartsWith("_unique_", StringComparison.Ordinal) ? field[8..] : field };
                        }
                        break;
                    }
                    case ILOpCode.Ret when stack.Count == 0:
                        foreach (var (invariant, obj, mem, type) in pending)
                            if (RunInvariant(invariant, obj, Cond.True, mem, $"{TypeShort(type)} breaks its invariant", "") is var holds
                                && holds.K != true && (holds.K == false || Feasible(_s.Not(holds))))
                                return _statics[(m, th)] = null;
                        return values;
                    default:
                        return _statics[(m, th)] = null;
                }
            }
        }
        catch (Unsupported ex)
        {
            if (fileBody || m.IsFSharp) _startupErrors[(m, th)] = ex.Message;
        }
        return _statics[(m, th)] = null;
    }

    // The objects of a class only static constructors make: those they
    // keep. Null for a class some method makes, one another assembly could
    // (Closed: no constructor it can call), a struct (boxed, not made by
    // new), or one no static constructor keeps.
    List<int>? Singletons(string type)
    {
        if (world.MadeOutsideCctors.Contains(type) || !world.Types.TryGetValue(type, out var d) || d is not var (m, h)
            || IsValueType(m, m.R.GetTypeDefinition(h)) || !Closed(m, m.R.GetTypeDefinition(h)) || !FriendsRead(m))
            return null;
        var list = new List<int>();
        // Made by the type's own, its bases' or the types it is nested in
        // (F# nests a union's case classes in it).
        var owners = new List<TypeDefinitionHandle>();
        // (Up to the F# union: a module around it needn't be modelled.)
        string? union = FSharpUnion(type);
        for (var t = h; !t.IsNil; t = m.R.GetTypeDefinition(t).GetDeclaringType())
        {
            owners.Add(t);
            if (union is not null && m.TypeName(t) == union)
                break;
        }
        for (var b = m.R.GetTypeDefinition(h).BaseType; !b.IsNil && b.Kind == HandleKind.TypeDefinition; b = m.R.GetTypeDefinition((TypeDefinitionHandle)b).BaseType)
            owners.Add((TypeDefinitionHandle)b);
        foreach (var th in owners)
            if (Statics(m, th) is not { } values)
                return null;
            else
                foreach (Val v in values.Values)
                    if (v.Ref is { } at && _regions[at.Mem].Fields?.Type == type && !list.Contains(at.Mem))
                        list.Add(at.Mem);
        return list.Count > 0 ? list : null;
    }

    // ---------------------------------------------------------- contracts

    const string Permutation = "Prove::EnsuresPermutation(Byte[])Void";
    const string ContractType = "System.Diagnostics.Contracts.Contract::";

    // Both Roslyn and F# pass the state machine type to Start. Collect
    // owners while scanning, then resolve MoveNext after all sites are known.
    IEnumerable<(MethodRef Caller, Callee Call, int Pc)> CallerSites(IEnumerable<MethodRef> methods,
        Dictionary<TypeDefinitionHandle, MethodRef> machines, Func<MethodRef, EntityHandle, Callee?>? resolve = null)
    {
        foreach (var caller in methods)
        {
            var m = caller.M;
            int rva = m.R.GetMethodDefinition(caller.H).RelativeVirtualAddress;
            if (rva == 0) continue;
            foreach (var (call, end) in Calls(m, m.Pe.GetMethodBody(rva).GetILReader(),
                resolve: resolve == null ? null : token => resolve(caller, token)))
            {
                if (call == null) continue;
                if (call.MethodArgs is [var type] && BuilderCall(call, "Start") &&
                    world.Types.TryGetValue(OpenName(type), out var machine) && machine is var (module, handle) && module == m)
                    machines[handle] = caller;
                yield return (caller, call, end - 5);
            }
        }
    }

    static MethodRef? TaskKickoff(MethodRef caller, Dictionary<TypeDefinitionHandle, MethodRef> machines) =>
        MethodName(caller.Key) == "MoveNext"
            ? machines.GetValueOrDefault(caller.M.R.GetMethodDefinition(caller.H).GetDeclaringType()) : null;

    // A copied F# clause is itself a call site. Mark task callers so the
    // proof runs their continuations without asserting a Boolean result.
    public Dictionary<MethodRef, CallerCheck> RequiresCallers(Module m)
    {
        var machines = new Dictionary<TypeDefinitionHandle, MethodRef>();
        var sites = new HashSet<MethodRef>();
        var requires = new Dictionary<MethodRef, bool>();
        var methods = m.R.MethodDefinitions.Select(h => world.Resolve(m, h).RequireDefinition());
        foreach (var (caller, call, pc) in CallerSites(methods, machines))
        {
            if (sites.Contains(caller)) continue;
            if (ClauseOf(call) == "Requires" && Copied(caller, pc)) sites.Add(caller);
            else if (call.Def is { } target && target.M != world.Types.GetValueOrDefault("System.Object")?.M)
            {
                if (!requires.TryGetValue(target, out bool has))
                {
                    // An interface states its contract in the companion class.
                    var stated = world.InterfaceSlots.TryGetValue(target, out var rule) ? rule.Template : target;
                    requires[target] = has = Clauses(stated).Any(c => c.Clause == "Requires" && !Copied(stated, c.Pc));
                }
                if (has) sites.Add(caller);
            }
        }
        return SourceCallers(m, sites, machines);
    }

    // GuardEnd ends the initial argument checks. BlockEnd also includes
    // explicit contracts. Both offsets point just past the last call.
    readonly Dictionary<MethodRef, (bool Has, int BlockEnd, int GuardEnd)> _contracts = new();
    public (bool Has, int BlockEnd, int GuardEnd) Contracts(MethodRef method)
    {
        if (_contracts.TryGetValue(method, out var known))
            return known;
        var result = StatedContract(method, registerSites: method == _execution?.Method);
        // One that must keep its type's invariant is proved on its own too,
        // and callers take its contract (and the invariant) for its body.
        // A private one (a lambda's body, an explicit implementation, a
        // method made into a function) is still run inline where its own
        // type calls it, maybe on an object not finished yet: its keeping
        // the invariant is checked in its own proof (KeepsPrivately).
        if (!result.Has && !IsPrivate(method) && PreservedInvariant(method) != null)
            result = (true, result.BlockEnd, result.GuardEnd);
        return _contracts[method] = result;
    }

    // Whether the method starts with guards or calls Contract.Requires, Ensures,
    // EndContractBlock, Prove.Modifies or Prove.EnsuresPermutation, and where
    // that block ends. A method-level Prove.Decreases also extends the block,
    // but on its own it leaves the method inline.
    (bool Has, int BlockEnd, int GuardEnd) StatedContract(MethodRef method, bool registerSites = false)
    {
        bool has = false;
        int blockEnd = 0, guardEnd = 0;
        Module m = method.M;
        var md = m.R.GetMethodDefinition(method.H);
        if (md.RelativeVirtualAddress != 0)
        {
            var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
            var il = body.GetILReader();
            bool inBody = false, prefix = true;
            bool instance = (md.Attributes & MethodAttributes.Static) == 0;
            Dictionary<int, int>? throws = null;
            foreach (var (callee, end) in Calls(m, il, method))
            {
                if (registerSites && callee != null)
                {
                    RegisterSite(callee.Key, end - 5);
                }
                // A clause that F# copied from a helper is not this method's own.
                if (m.IsFSharp && ClauseOf(callee) != null && Copied(method, end - 5))
                {
                    prefix = false;
                    continue;
                }
                // Split a leading direct throw from a following Ensures only.
                // A method without a contract keeps its executable throws.
                if (prefix && callee != null && body.ExceptionRegions.IsEmpty &&
                    DirectThrow(il, guardEnd, end, instance, callee, out int branch))
                {
                    (throws ??= [])[branch] = end + 1;
                    guardEnd = end + 1;
                    continue;
                }
                // Typed exception checks execute guards, even in inline helpers.
                if (prefix && callee != null && (ArgumentGuard(callee) || ZeroArgumentGuard(callee))
                    && !body.ExceptionRegions.Any(r => end - 5 >= r.TryOffset && end - 5 < r.TryOffset + r.TryLength)
                    && DirectGuard(il, guardEnd, end, instance, callee.Sig.ParameterTypes.Length == 3))
                {
                    guardEnd = end;
                    if (!TypedThrows)
                    {
                        has = true;
                        if (registerSites) _entrySites.Add(end - 5);
                        blockEnd = end;
                    }
                    continue;
                }
                prefix = false;
                string? key = callee?.Key;
                if (key == LoopInvariant)
                {
                    _loopMethods.Add(method);
                    inBody = true;
                }
                else if (!inBody && key is Modifies or ReadOnlyMarker)
                {
                    _framedMethods.Add(method);
                    (has, blockEnd) = (true, end);
                }
                else if (key == Permutation || key is not null && key.StartsWith(ContractType, StringComparison.Ordinal)
                    && Short(key)[ContractType.Length..] is "Requires" or "Ensures" or "EndContractBlock")
                    (has, blockEnd) = (true, end);
                else if (!inBody && key is not null && key.StartsWith("Prove::Decreases(", StringComparison.Ordinal))
                {
                    _explicitMeasures.Add(method);
                    blockEnd = end;
                }
            }
            if (throws != null && blockEnd >= guardEnd) _throwGuards[method] = throws;
        }
        return (has, blockEnd, guardEnd);
    }

    // Object invariants, as Code Contracts had them: a type's method marked
    // [ContractInvariantMethod] calls Contract.Invariant(c) for each. They
    // hold of every object of the type between calls to it from outside:
    //
    //   a public constructor must leave them true; one that isn't public
    //   (a factory's, a record's copy for `with`) is checked where `new`
    //   calls it, against what that caller knows;
    //   a method that isn't private and may change memory assumes them of
    //   `this` on entry and must leave them true on each return; a call to
    //   one must meet them before (a method of the type itself may have
    //   broken them for a while) and gives them back after;
    //   an argument of the type comes with them, and so does `this` of a
    //   method that isn't private (a private one may run while they are
    //   broken; passing such an object on as an argument isn't caught).
    //
    // Methods that change nothing (getters), and the members a compiler writes
    // for records and unions (but setters), are read as before. Fields must
    // be changed only by methods of the hierarchy, as with Code Contracts.
    // Keep the nearest declaration as the handle for the entire conjunction.
    MethodRef? BaseInvariant(string type)
    {
        if (!world.Types.TryGetValue(type, out var d) || d is not var (m, h)) return null;
        var parent = m.R.GetTypeDefinition(h).BaseType;
        return parent.IsNil || m.TypeName(parent) is "System.Object" or "System.ValueType"
            ? null : InvariantOf(m.TypeName(parent));
    }

    bool IncludesInvariant(MethodRef? invariant, MethodRef required)
    {
        for (var current = invariant; current != null; current = BaseInvariant(DeclaringType(current)))
            if (current == required) return true;
        return false;
    }

    readonly Dictionary<string, MethodRef?> _invariants = new();
    MethodRef? InvariantOf(string type)
    {
        if (type is null)
            return null;
        if (_invariants.TryGetValue(type, out var known))
            return known;
        MethodRef? found = null;
        if (world.Types.TryGetValue(type, out var t) && t is { } td)
            foreach (var h in td.M.R.GetTypeDefinition(td.H).GetMethods())
                if (td.M.HasAttribute(h, "ContractInvariantMethodAttribute"))
                {
                    var md = td.M.R.GetMethodDefinition(h);
                    if (md.Attributes.HasFlag(MethodAttributes.Static) || md.GetParameters().Count > 0 && md.DecodeSignature(new TypeText(td.M), null).ParameterTypes.Length > 0)
                        throw new Unsupported($"[ContractInvariantMethod] {td.M.R.GetString(md.Name)} of {type}: an instance method with no parameters");
                    if (found is not null)
                        throw new Unsupported($"two [ContractInvariantMethod] methods in {type}");
                    found = world.Resolve(td.M, h).Def;
                }
        // An F# union's case: the union's invariant.
        if (found is null && FSharpUnion(type) is string union && union != type)
            found = InvariantOf(union);
        return _invariants[type] = found ?? BaseInvariant(type);
    }

    static bool IsCtor(MethodRef method) => method.M.R.GetString(method.M.R.GetMethodDefinition(method.H).Name) == ".ctor";

    static string DeclaringType(MethodRef method) => method.M.TypeName(method.M.R.GetMethodDefinition(method.H).GetDeclaringType());

    static bool IsPrivate(MethodRef method)
        => (method.M.R.GetMethodDefinition(method.H).Attributes & MethodAttributes.MemberAccessMask) == MethodAttributes.Private;

    // Only reference parameters whose invariant RunSpec takes on entry.
    MethodRef? ArgumentInvariant(string? type)
        => type != null && InvariantOf(type) is { } inv && !PublicCases(DeclaringType(inv)) && !StructUnion(DeclaringType(inv))
            && TrySlotOf(type) is { Kind: 'r' } ? inv : null;

    // An outside caller may give an object to a method without a contract.
    // Prove preservation separately, leaving the method inline at calls.
    public bool ChecksArguments(MethodRef method)
    {
        var md = method.M.R.GetMethodDefinition(method.H);
        return md.RelativeVirtualAddress != 0
            && md.DecodeSignature(new TypeText(method.M), null).ParameterTypes.Any(HasArgumentInvariant)
            && !(IsGenerated(method) && RecordMembers.Contains(method.M.R.GetString(md.Name)))
            && (ProvedAlone(method) || CalledOutside(method)) && WritesMemory(method);
    }

    // Whether the method must leave its type's invariant true: a
    // constructor, or a method that isn't private and may change memory.
    // A private method proved on its own because it must keep its type's
    // invariant (Contracts leaves it to its callers to run inline).
    public bool KeepsPrivately(MethodRef method)
        => IsPrivate(method) && !StatedContract(method).Has && PreservedInvariant(method) != null;

    MethodRef? PreservedInvariant(MethodRef method)
    {
        var md = method.M.R.GetMethodDefinition(method.H);
        if (md.Attributes.HasFlag(MethodAttributes.Static) || md.RelativeVirtualAddress == 0)
            return null;
        var inv = InvariantOf(DeclaringType(method));
        if (inv is null || inv == method)
            return null;
        // A constructor checked where `new` calls it (NewObjectNeedsCheck)
        // isn't proved on its own; nor an F# union's own, which only its
        // cases' constructors call: the case made is checked.
        // (A struct union's is left to be proved on its own, as any
        // struct's; F# makes its cases with initobj and has none. Its
        // invariant is never taken on trust: StructUnion.)
        if (CheckedAtNew(method) || IsCtor(method) && FSharpUnion(DeclaringType(method)) == DeclaringType(method)
            && !IsValueType(method.M, method.M.R.GetTypeDefinition(method.M.R.GetMethodDefinition(method.H).GetDeclaringType())))
            return null;
        return IsCtor(method) || MayChangeReceiver(method) ? inv : null;
    }

    bool MayChangeReceiver(MethodRef method)
    {
        var md = method.M.R.GetMethodDefinition(method.H);
        // What the compiler writes for a record or union (Equals, GetHashCode,
        // ToString, CompareTo, <Clone>$, ...) changes no object but a new
        // one: read as written. Only these, by name: other generated members
        // (setters, event accessors) write `this` and stay checked.
        // <Clone>$ runs the copy constructor: one written by hand may change
        // the original, so then it stays checked.
        if (IsGenerated(method) && RecordMembers.Contains(method.M.R.GetString(md.Name))
            && !(method.M.R.GetString(md.Name) == "<Clone>$" && HasHandWrittenCopyCtor(method)))
            return false;
        // A private method keeps it too when code outside may call it (a
        // lambda's body, a method made into a function, an explicit
        // implementation), whether or not it may take it on trust
        // (RunsFinished): it may run on a finished object.
        return (!IsPrivate(method) || CalledOutside(method)) && WritesMemory(method);
    }

    static readonly HashSet<string> RecordMembers =
        ["Equals", "GetHashCode", "ToString", "CompareTo", "PrintMembers", "<Clone>$", "get_EqualityContract",
         "Deconstruct", "__DebugDisplay", "get_Tag"];

    // A constructor whose invariant is checked where `new` calls it, against
    // what that caller knows: one a factory or a record's `with` calls. That
    // is a class's constructor that states no contract (one that does keeps
    // the invariant itself, so callers can use its contract) and that no
    // derived class can call as its base: of a sealed class, or private in a
    // class no nested class derives from (a nested one may call it).
    // Struct constructors, often run on a local by `call`, are proved on
    // their own.
    bool CheckedAtNew(MethodRef method)
    {
        if (!IsCtor(method) || IsPublic(method) || StatedContract(method).Has)
            return false;
        var md = method.M.R.GetMethodDefinition(method.H);
        var td = method.M.R.GetTypeDefinition(md.GetDeclaringType());
        if (IsValueType(method.M, td))
            return false;
        // An F# union's case: made only by the union's NewX and its static
        // constructor.
        string type = method.M.TypeName(md.GetDeclaringType());
        if (FSharpUnion(type) is string union && union != type)
            return true;
        return (td.Attributes & TypeAttributes.Sealed) != 0
            || (IsPrivate(method) && !NestedDerives(method.M, md.GetDeclaringType(), td));
    }

    static bool NestedDerives(Module m, TypeDefinitionHandle type, TypeDefinition within)
    {
        foreach (var nh in within.GetNestedTypes())
        {
            var nested = m.R.GetTypeDefinition(nh);
            if (nested.BaseType.Kind == HandleKind.TypeDefinition && (TypeDefinitionHandle)nested.BaseType == type)
                return true;
            // Generic bases (TypeSpecification) aren't decoded: assume one.
            if (nested.BaseType.Kind == HandleKind.TypeSpecification)
                return true;
            if (NestedDerives(m, type, nested))
                return true;
        }
        return false;
    }

    // Whether code outside the assembly can call the method: it and every
    // type it is in are public (or protected), and it isn't generated.
    public static bool CallableOutside(MethodRef method)
    {
        var r = method.M.R;
        var md = r.GetMethodDefinition(method.H);
        // F# marks a union's NewX generated, but it is how any code makes a
        // case: [CompilationMapping] says it is one of the union's members.
        bool generated = IsGenerated(method) && !method.M.Has(md.GetCustomAttributes(), "CompilationMappingAttribute");
        // The runtime calls the entry point (top-level statements' <Main>$
        // too) and a module initializer, and native code an export, with no
        // caller to check what they make.
        if (method.M.Pe.PEHeaders.CorHeader?.EntryPointTokenOrRelativeVirtualAddress == MetadataTokens.GetToken(method.H)
            || method.M.Has(md.GetCustomAttributes(), "ModuleInitializerAttribute")
            || method.M.Has(md.GetCustomAttributes(), "UnmanagedCallersOnlyAttribute"))
            return true;
        if (generated || r.GetString(md.Name).StartsWith('<'))
            return false;
        var access = md.Attributes & MethodAttributes.MemberAccessMask;
        // Run from outside without being public: a virtual method (an
        // explicit interface implementation, an override in an internal
        // type reached through a public base or interface), and the static
        // constructor of a type with a field others read.
        // (A compiler's state machine's MoveNext too: RunSpec reports it.)
        if ((md.Attributes & MethodAttributes.Virtual) != 0)
            return true;
        // Any code that touches the type runs it, and what it makes may
        // leave through any member.
        if (r.GetString(md.Name) == ".cctor")
            return true;
        if (access is not (MethodAttributes.Public or MethodAttributes.Family or MethodAttributes.FamORAssem))
            return false;
        for (var th = md.GetDeclaringType(); !th.IsNil; )
        {
            var td = r.GetTypeDefinition(th);
            var vis = td.Attributes & TypeAttributes.VisibilityMask;
            if (vis is not (TypeAttributes.Public or TypeAttributes.NestedPublic or TypeAttributes.NestedFamily or TypeAttributes.NestedFamORAssem)
                || method.M.Has(td.GetCustomAttributes(), "CompilerGeneratedAttribute"))
                return false;
            th = td.GetDeclaringType();
        }
        return true;
    }

    // A method of a compiler's state machine (<M>d__0: an iterator's or
    // async method's MoveNext).
    static bool StateMachine(MethodRef method)
    {
        var r = method.M.R;
        string tn = r.GetString(r.GetTypeDefinition(r.GetMethodDefinition(method.H).GetDeclaringType()).Name);
        // <M>d__3, and an async lambda's or local function's <<M>b__0_0>d.
        return tn.StartsWith('<') && tn.Contains(">d", StringComparison.Ordinal);
    }

    // The type whose static constructor is the spec, if it is one, and
    // what it stored so far (read back only if it has no branches).
    TypeDefinitionHandle _cctorOf;
    Module? _cctorModule;
    bool _cctorStraight;

    static int PeekToken(BlobReader r) => r.ReadInt32();

    bool InCctorUnderProof(Module m, MethodRef method)
    {
        var md = m.R.GetMethodDefinition(method.H);
        return _cctorModule == m && _cctorOf == md.GetDeclaringType() && m.R.GetString(md.Name) == ".cctor";
    }

    // A private method that runs only on a finished object: a lambda's
    // body, a method made into a function, an explicit implementation.
    // Unless its type's constructors may run it on the object they are
    // making: one that makes a function or a closure, or calls through an
    // interface or virtually, there or in a method of the type it calls.
    bool CalledOutside(MethodRef method)
        => FunctionBody(method) || (method.M.R.GetMethodDefinition(method.H).Attributes & MethodAttributes.Virtual) != 0
            || world.FunctionTargetsOf(method.M).Contains(method.H);

    bool RunsFinished(MethodRef method)
    {
        var md = method.M.R.GetMethodDefinition(method.H);
        if (!CalledOutside(method))
            return false;
        // Nor one the constructors run themselves.
        var (lets, reached) = ConstructorsLetOut(method.M, md.GetDeclaringType());
        return !lets && !reached.Contains(method.H);
    }

    readonly Dictionary<(Module, TypeDefinitionHandle), (bool, HashSet<MethodDefinitionHandle>)> _letsOut = new();
    // Whether `this` may leave the type's constructors before they finish:
    // stored anywhere (a field, its own too), returned, passed to a method as an argument
    // (a delegate's target too), called virtually, or given to another
    // assembly's code; or on the stack where paths meet. The stack is
    // followed value by value, which are `this` (ldarg.0 in an instance
    // method, through casts and dup). The type's own methods and its base
    // constructors in the module that get `this` as their object are read
    // too, and are what the constructors reach.
    (bool Lets, HashSet<MethodDefinitionHandle> Reached) ConstructorsLetOut(Module m, TypeDefinitionHandle type)
    {
        if (_letsOut.TryGetValue((m, type), out var known))
            return known;
        var seen = new HashSet<MethodDefinitionHandle>();
        var work = new Stack<MethodDefinitionHandle>(m.R.GetTypeDefinition(type).GetMethods()
            .Where(mh => m.R.GetString(m.R.GetMethodDefinition(mh).Name) == ".ctor"));
        bool lets = false;
        while (!lets && work.Count > 0)
        {
            var h = work.Pop();
            if (!seen.Add(h))
                continue;
            var md = m.R.GetMethodDefinition(h);
            if (md.RelativeVirtualAddress == 0)
                continue;
            bool instance = (md.Attributes & MethodAttributes.Static) == 0;
            var stack = new List<bool>();
            bool Pop() { if (stack.Count == 0) return false; bool v = stack[^1]; stack.RemoveAt(stack.Count - 1); return v; }
            bool PopN(int n) { bool any = false; for (int i = 0; i < n; i++) any |= Pop(); return any; }
            var il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
            while (!lets && il.RemainingBytes > 0)
            {
                int op = il.ReadByte();
                if (op == 0xFE)
                    op = 0xFE00 | il.ReadByte();
                var code = (ILOpCode)op;
                switch (code)
                {
                    case ILOpCode.Ldarg_0:
                        stack.Add(instance);
                        continue;
                    case ILOpCode.Ldarg_s or ILOpCode.Ldarga_s:
                    {
                        int n = il.ReadByte();
                        stack.Add(instance && n == 0);
                        continue;
                    }
                    case ILOpCode.Ldarg or ILOpCode.Ldarga:
                    {
                        int n = il.ReadUInt16();
                        stack.Add(instance && n == 0);
                        continue;
                    }
                    // Returned (a helper's `return this`): its caller has it.
                    case ILOpCode.Ret:
                        lets = stack.Count > 0 && stack[^1];
                        continue;
                    case ILOpCode.Dup:
                    {
                        bool v = Pop();
                        stack.Add(v);
                        stack.Add(v);
                        continue;
                    }
                    case ILOpCode.Castclass or ILOpCode.Isinst or ILOpCode.Box or ILOpCode.Unbox_any:
                        il.ReadInt32();
                        stack.Add(Pop());
                        continue;
                    case ILOpCode.Stfld:
                    {
                        // `this` kept in a field, its own too (read back, it
                        // isn't followed).
                        il.ReadInt32();
                        bool value = Pop();
                        Pop();
                        lets = value;
                        continue;
                    }
                    case ILOpCode.Calli:
                        lets = true;
                        continue;
                    case ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj:
                    {
                        var t = MetadataTokens.EntityHandle(il.ReadInt32());
                        var (count, hasThis, returns) = CallShape(m, t);
                        bool passed = PopN(count);
                        bool receiver = hasThis && code != ILOpCode.Newobj && Pop();
                        if (returns || code == ILOpCode.Newobj)
                            stack.Add(false);
                        if (passed)
                        {
                            lets = true;
                            continue;
                        }
                        if (!receiver)
                            continue;
                        // Called on `this`: virtually it may run any override;
                        // another assembly's code may do anything with it
                        // (object's constructor does nothing).
                        // (callvirt of a method that isn't virtual, as F#
                        // writes, runs that method.)
                        if (t.Kind != HandleKind.MethodDefinition)
                        {
                            lets = code == ILOpCode.Callvirt || CalleeName(m, t) != "System.Object::.ctor";
                            continue;
                        }
                        var callee = m.R.GetMethodDefinition((MethodDefinitionHandle)t);
                        if (code == ILOpCode.Callvirt && (callee.Attributes & MethodAttributes.Virtual) != 0)
                        {
                            lets = true;
                            continue;
                        }
                        // The type's own or a base class's in the module: read.
                        if (InChain(m, type, callee.GetDeclaringType()))
                            work.Push((MethodDefinitionHandle)t);
                        else
                            lets = true;
                        continue;
                    }
                    case ILOpCode.Switch:
                    {
                        IlDecoder.SkipSwitch(ref il);
                        lets = PopN(1) || stack.Contains(true);
                        continue;
                    }
                }
                // Paths meet at a branch's target: `this` on the stack there
                // isn't followed.
                // (A branch's own operands, a test of `this`, are consumed.)
                if (IlRules.DirectBranch((int)code))
                {
                    PopN(StackEffect(code).Pops);
                    lets = stack.Contains(true);
                    il.Offset += OperandSize(code);
                    continue;
                }
                var (pops, pushes) = StackEffect(code);
                bool popped = PopN(pops);
                // Stored (a local, an argument, a static, an array, memory)
                // or returned: kept where it isn't followed.
                if (popped && !IlRules.ConsumesReceiver((int)code))
                {
                    lets = true;
                    continue;
                }
                for (int i = 0; i < pushes; i++)
                    stack.Add(false);
                il.Offset += OperandSize(code);
            }
        }
        return _letsOut[(m, type)] = (lets, seen);
    }

    // `of` is `type` or one of its base classes in the module.
    static bool InChain(Module m, TypeDefinitionHandle type, TypeDefinitionHandle of)
    {
        for (var t = type; ;)
        {
            if (t == of)
                return true;
            var bt = m.R.GetTypeDefinition(t).BaseType;
            if (bt.Kind != HandleKind.TypeDefinition)
                return false;
            t = (TypeDefinitionHandle)bt;
        }
    }

    static string CalleeName(Module m, EntityHandle t)
    {
        if (t.Kind == HandleKind.MethodSpecification)
            t = m.R.GetMethodSpecification((MethodSpecificationHandle)t).Method;
        if (t.Kind != HandleKind.MemberReference)
            return "";
        var mr = m.R.GetMemberReference((MemberReferenceHandle)t);
        return mr.Parent.Kind == HandleKind.TypeReference
            ? m.TypeName(mr.Parent) + "::" + m.R.GetString(mr.Name) : "";
    }

    // A call's arguments (without its object), whether it takes an object
    // and whether it returns a value.
    static (int Count, bool HasThis, bool Returns) CallShape(Module m, EntityHandle t)
    {
        if (t.Kind == HandleKind.MethodSpecification)
            t = m.R.GetMethodSpecification((MethodSpecificationHandle)t).Method;
        var sig = t.Kind == HandleKind.MethodDefinition
            ? m.R.GetMethodDefinition((MethodDefinitionHandle)t).DecodeSignature(new TypeText(m), null)
            : m.R.GetMemberReference((MemberReferenceHandle)t).DecodeMethodSignature(new TypeText(m), null);
        return (sig.ParameterTypes.Length, sig.Header.IsInstance, sig.ReturnType != "Void");
    }

    // How many values an instruction pops and pushes (not a call's).
    static readonly Dictionary<ILOpCode, (int, int)> _stackEffects = typeof(System.Reflection.Emit.OpCodes)
        .GetFields().Select(f => (System.Reflection.Emit.OpCode)f.GetValue(null)!)
        .ToDictionary(o => (ILOpCode)(ushort)o.Value, o => (Count(o.StackBehaviourPop.ToString(), "Pop"), Count(o.StackBehaviourPush.ToString(), "Push")));
    static int Count(string behaviour, string prefix)
        => behaviour is "Pop0" or "Push0" or "Varpop" or "Varpush" ? 0 : behaviour.Split('_').Length;
    static (int Pops, int Pushes) StackEffect(ILOpCode code) => _stackEffects.TryGetValue(code, out var e) ? e : (0, 0);

    // C#'s local function (<M>g__Local|0_0): made into a function, it is
    // proved as a lambda's body is.
    static bool LocalFunction(MethodRef method)
    {
        string name = method.M.R.GetString(method.M.R.GetMethodDefinition(method.H).Name);
        return name.StartsWith('<') && name.Contains(">g__", StringComparison.Ordinal);
    }

    // Whether the method's type holds what a closure captured (instance
    // fields: a display class, an F# closure with fields).
    static bool Captures(MethodRef method)
    {
        var r = method.M.R;
        var md = r.GetMethodDefinition(method.H);
        if ((md.Attributes & MethodAttributes.Static) != 0)
            return false;
        var td = r.GetTypeDefinition(md.GetDeclaringType());
        // A lambda on the user's own type captures only `this`.
        string tn = r.GetString(td.Name);
        if (!(tn.StartsWith("<>c__DisplayClass", StringComparison.Ordinal) || tn.Contains('@')))
            return false;
        return td.GetFields().Any(fh => (r.GetFieldDefinition(fh).Attributes & FieldAttributes.Static) == 0);
    }

    // The methods of a module that it makes into functions (ldftn).
    public static HashSet<(Module, MethodDefinitionHandle)> FunctionTargets(World world, Module m)
    {
        var found = new HashSet<(Module, MethodDefinitionHandle)>();
        foreach (var h in m.R.MethodDefinitions)
        {
            var md = m.R.GetMethodDefinition(h);
            if (md.RelativeVirtualAddress == 0)
                continue;
            var il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
            while (il.RemainingBytes > 0)
            {
                int op = il.ReadByte();
                if (op == 0xFE)
                    op = 0xFE00 | il.ReadByte();
                var code = (ILOpCode)op;
                if (InstructionEffects.MethodPointer((int)code))
                {
                    var t = MetadataTokens.EntityHandle(il.ReadInt32());
                    if (t.Kind == HandleKind.MethodDefinition)
                        found.Add((m, (MethodDefinitionHandle)t));
                    else
                    {
                        // Of a generic type or method, or another assembly's
                        // (a friend's ldftn of an internal one): a reference.
                        try
                        {
                            if (world.Resolve(m, t).Def is { } d)
                                found.Add((d.M, d.H));
                        }
                        catch (Unsupported) { }
                    }
                    continue;
                }
                if (code == ILOpCode.Switch)
                {
                    IlDecoder.SkipSwitch(ref il);
                    continue;
                }
                il.Offset += OperandSize(code);
            }
        }
        return found;
    }

    // A lambda's body (C#'s <M>b__0_0, in <>c or a display class) or an F#
    // closure's (a method of a class named f@12): what a function value
    // runs when called, by any code it is passed to.
    public static bool FunctionBody(MethodRef method)
    {
        var r = method.M.R;
        var md = r.GetMethodDefinition(method.H);
        string name = r.GetString(md.Name);
        if (name is ".ctor" or ".cctor")
            return false;
        if (name.StartsWith('<') && name.Contains(">b__", StringComparison.Ordinal))
            return true;
        for (var th = md.GetDeclaringType(); !th.IsNil; th = r.GetTypeDefinition(th).GetDeclaringType())
            if (r.GetString(r.GetTypeDefinition(th).Name).Contains('@'))
                return true;
        return false;
    }

    // A record's constructor that takes one of its own type, not generated.
    static bool HasHandWrittenCopyCtor(MethodRef method)
    {
        var m = method.M;
        var th = m.R.GetMethodDefinition(method.H).GetDeclaringType();
        string self = m.TypeName(th);
        foreach (var ch in m.R.GetTypeDefinition(th).GetMethods())
        {
            var cd = m.R.GetMethodDefinition(ch);
            if (m.R.GetString(cd.Name) != ".ctor" || m.Has(cd.GetCustomAttributes(), "CompilerGeneratedAttribute"))
                continue;
            var sig = cd.DecodeSignature(new TypeText(m), null);
            // A generic record's parameter is its own instantiation (R`1<!0>).
            if (sig.ParameterTypes.Length == 1 && OpenName(sig.ParameterTypes[0]) == OpenName(self))
                return true;
        }
        return false;
    }

    // Whether the method makes, with `newobj`, an object whose invariant is
    // checked there (NewObjectNeedsCheck), outside the type's generated
    // members: such a method is proved even without a contract. So does one
    // that makes a case of an F# union with an invariant (by `call NewX`),
    // or calls a method of its assembly that states no contract and makes
    // one: a private helper isn't proved on its own.
    public bool MakesCheckedObject(MethodRef method)
    {
        var md = method.M.R.GetMethodDefinition(method.H);
        if (md.RelativeVirtualAddress == 0 || (IsGenerated(method) && RecordMembers.Contains(method.M.R.GetString(md.Name))))
            return false;
        // What F# writes for a union: its cases' NewX and singleton getters
        // ([CompilationMapping(UnionCase)]). A case is checked where NewX
        // is called, not in NewX, which takes anything.
        // With public cases, NewX is proved: any code may call it.
        // (Its static constructor is proved as any: a case it makes
        // without fields is checked at its newobj.)
        if (FSharpUnion(DeclaringType(method)) is string union
            && method.M.Has(md.GetCustomAttributes(), "CompilationMappingAttribute")
            && !(PublicCases(union) && method.M.R.GetString(md.Name).StartsWith("New", StringComparison.Ordinal)))
            return false;
        if (_makes.TryGetValue(method.Key, out bool known))
            return known;
        return _makes[method.Key] = Makes(method, new HashSet<string> { method.Key });
    }
    readonly Dictionary<string, bool> _makes = new();

    // Proved on its own when it makes a checked object (the driver's
    // choice): a caller needn't count what it makes.
    bool ProvedAlone(MethodRef method)
        => CallableOutside(method) || FunctionBody(method) || world.FunctionTargetsOf(method.M).Contains(method.H);

    bool Makes(MethodRef method, HashSet<string> seen)
    {
        var md = method.M.R.GetMethodDefinition(method.H);
        if (md.RelativeVirtualAddress == 0)
            return false;
        var il = method.M.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
        while (il.RemainingBytes > 0)
        {
            int op = il.ReadByte();
            if (op == 0xFE)
                op = 0xFE00 | il.ReadByte();
            var code = (ILOpCode)op;
            if (code == ILOpCode.Newobj)
            {
                var token = MetadataTokens.EntityHandle(il.ReadInt32());
                try
                {
                    var callee = world.Resolve(method.M, token);
                    if (callee.Def is { } c)
                    {
                        if (NewObjectNeedsCheck(c, out _))
                            return true;
                        // One that isn't checked at `new` (an internal
                        // class's) runs what it makes inline, unproved.
                        if (c.M == method.M && !StatedContract(c).Has && !ProvedAlone(c) && seen.Add(c.Key) && Makes(c, seen))
                            return true;
                    }
                }
                catch (Unsupported) { }  // not known here: the rest is still read
                continue;
            }
            if (code is ILOpCode.Call or ILOpCode.Callvirt)
            {
                // A call that can't be resolved (a name two assemblies
                // define) is passed over: what it runs isn't known here.
                Callee callee;
                try { callee = world.Resolve(method.M, MetadataTokens.EntityHandle(il.ReadInt32())); }
                catch (Unsupported) { continue; }
                if (callee.Def is not { } c)
                    continue;
                try
                {
                    if (UncheckedMaker(c))
                        return true;
                    if (c.M == method.M && !StatedContract(c).Has && !ProvedAlone(c) && seen.Add(c.Key) && Makes(c, seen))
                        return true;
                }
                catch (Unsupported) { }
                continue;
            }
            if (InstructionEffects.MethodPointer((int)code))
            {
                // A function made of a union's NewX takes anything.
                var fnToken = MetadataTokens.EntityHandle(il.ReadInt32());
                try
                {
                    if (world.Resolve(method.M, fnToken).Def is { } t && UncheckedMaker(t))
                        return true;
                }
                catch (Unsupported) { }
                continue;
            }
            if (code == ILOpCode.Switch)
            {
                IlDecoder.SkipSwitch(ref il);
                continue;
            }
            il.Offset += OperandSize(code);
        }
        return false;
    }

    // An F# union's NewX for a case checked where it is called (private
    // cases, an invariant): it takes anything itself.
    bool UncheckedMaker(MethodRef c)
    {
        var cd = c.M.R.GetMethodDefinition(c.H);
        return FSharpUnion(DeclaringType(c)) is string union && union == DeclaringType(c) && !PublicCases(union) && !StructUnion(union)
            && InvariantOf(union) is not null && c.M.R.GetString(cd.Name).StartsWith("New", StringComparison.Ordinal)
            && c.M.Has(cd.GetCustomAttributes(), "CompilationMappingAttribute");
    }

    static bool IsPublic(MethodRef method)
        => (method.M.R.GetMethodDefinition(method.H).Attributes & MethodAttributes.MemberAccessMask) == MethodAttributes.Public;

    static bool IsGenerated(MethodRef method)
        => method.M.Has(method.M.R.GetMethodDefinition(method.H).GetCustomAttributes(), "CompilerGeneratedAttribute");

    // An object made by `new` with a constructor that isn't public, of a type
    // with an invariant: the invariant is checked there, against what the
    // caller knows (see KeepsInvariant).
    bool NewObjectNeedsCheck(MethodRef ctor, [System.Diagnostics.CodeAnalysis.NotNullWhen(true)] out MethodRef? invariant)
    {
        invariant = InvariantOf(DeclaringType(ctor));
        // (Asked at a newobj only: an F# union's own constructor, which its
        // cases call as their base, makes a whole case with `new U(tag)`.)
        return invariant is not null && (CheckedAtNew(ctor)
            || IsCtor(ctor) && FSharpUnion(DeclaringType(ctor)) == DeclaringType(ctor));
    }

    // The getter F# writes for a union case without fields. Every call
    // returns the same object.
    bool SingletonCase(Callee callee) =>
        callee.Def is { } def && !callee.HasThis && callee.Sig.ParameterTypes.Length == 0 &&
        FSharpUnion(DeclaringType(def)) != null &&
        def.M.FSharpMapping(def.M.R.GetMethodDefinition(def.H).GetCustomAttributes(), Module.FSharpKind.UnionCase, out _);

    // An F# union whose cases any code can make (its NewX public): one made
    // outside what is proved may break its invariant, so the invariant is
    // checked (each NewX is proved, and fails) but never taken on trust.
    // `type T = private | ...` keeps the cases to the module's own code.
    bool PublicCases(string type)
        => FSharpUnion(type) == type && world.Types.TryGetValue(type, out var u) && u is var (um, uh)
           && (!FriendsRead(um) || HasFriends(um) || SeenOutside(um, uh) && um.R.GetTypeDefinition(uh).GetMethods().Any(h => um.R.GetMethodDefinition(h) is var nd
               && (nd.Attributes & MethodAttributes.MemberAccessMask) == MethodAttributes.Public
               && um.R.GetString(nd.Name).StartsWith("New", StringComparison.Ordinal)
               && um.Has(nd.GetCustomAttributes(), "CompilationMappingAttribute")));

    // An F# struct union: a case is a struct, made without `new` checks
    // (default(T) too), so its invariant is never taken on trust.
    bool StructUnion(string type)
        => FSharpUnion(type) == type && world.Types.TryGetValue(type, out var u) && u is var (um, uh)
           && IsValueType(um, um.R.GetTypeDefinition(uh));

    int _inInvariant;

    // Runs the invariant method on obj: checks its Invariant calls (check
    // is what a failure says) or, with check null, assumes them. Returns the
    // path on which they hold; a null obj has none to hold.
    // A check before a call (atMethod set) is reported at the call: the
    // caller passed an object that doesn't hold it.
    Cond RunInvariant(MethodRef invariant, Val obj, Cond path, ImmutableDictionary<int, string> mem, string? check, string where,
        MethodRef? atMethod = null, int atPc = -1, string? receiverType = null)
    {
        string owner = DeclaringType(invariant);
        if (BaseInvariant(owner) is { } parent)
            path = RunInvariant(parent, obj, path, mem, check, where, atMethod, atPc, receiverType);
        if (receiverType != null && receiverType != owner && check != null)
            check += $" inherited from {TypeShort(owner)}";
        if (check is null && (PublicCases(owner) || StructUnion(owner)))
            return path;
        if (check is null) AssumesInvariant.Add(owner);
        Cond isNull = obj.Null ?? Cond.False;
        var pass = new Pass { Invariant = check ?? "", Where = where, CallSiteMethod = atMethod, CallSitePc = atPc };
        List<Return> rets;
        // An invariant is a proof obligation. The protected caller cannot
        // catch its failure, and must still catch exceptions after the check.
        var previous = _catchSite;
        _catchSite = null;
        _inInvariant++;
        try { rets = Run(invariant, [obj], [], _s.And(path, _s.Not(isNull)), mem, pass); }
        finally
        {
            _inInvariant--;
            _catchSite = previous;
        }
        Cond held = rets.Aggregate(Cond.False, (c, r) => _s.Or(c, r.Path));
        return isNull.K == false ? held : _s.Or(_s.And(path, isNull), held);
    }

    // A caller owes the preconditions even inside a try block. Only the
    // application call, including a configured exception, can reach its handler.
    List<Return> RunCallContract(MethodRef target, Val[] args, string[] methodArgs, Cond path,
        ImmutableDictionary<int, string> memory, Pass pass)
    {
        var previous = _catchSite;
        _catchSite = null;
        _contractDepth++;
        try { return Run(target, args, methodArgs, path, memory, pass); }
        finally { _contractDepth--; _catchSite = previous; }
    }

    // The parts of a contract block a pass skips. The block runs once
    // before the body and once after it, and each part of it speaks of one
    // side: a Requires of the memory before (after the body it isn't asked
    // again: `D == 1` may divide by a D the body has since zeroed), an
    // Ensures of the memory after, but for its OldValue operands, which
    // speak of before. The pass before skips each Ensures but those operands
    // (and empties the stack at its end); the pass after skips each Requires,
    // and each operand with its OldValue call, which gives the kept value.
    readonly Dictionary<MethodRef, (List<(int From, int To, bool Clear)> Before, List<(int From, int To, int OldAt)> After, string? Problem)> _contractParts = new();
    bool SkipContractPart(MethodRef method, Pass pass, State st)
    {
        var parts = ContractParts(method);
        if (parts.Problem is not null)
            throw new Unsupported(parts.Problem);
        // Drop the whole expression, including any OldValue operands and
        // partial arithmetic, on both passes of the selected call summary.
        if (_omitEnsures is { } omitted && omitted.Method == method && pass.CallSite != null
            && st.Pc == Math.Max(omitted.Start, ClosureSetupEnd(method)))
        {
            if (pass.After) _mutationApplied = true;
            st.Pc = omitted.End;
            return true;
        }
        if (!pass.After)
        {
            foreach (var (from, to, clear) in parts.Before)
                if (st.Pc == Math.Max(from, ClosureSetupEnd(method)))
                {
                    st.Pc = to;
                    if (clear)
                        st.Stack.Clear();
                    return true;
                }
            return false;
        }
        foreach (var (from, to, oldAt) in parts.After)
            if (st.Pc == Math.Max(from, ClosureSetupEnd(method)))
            {
                st.Pc = to;
                if (oldAt >= 0)
                    st.Stack.Add(pass.Old.TryGetValue(oldAt, out Val? old) ? old
                        : throw new Unsupported("Contract.OldValue on a path the first pass didn't take"));
                return true;
            }
        return false;
    }

    // Where the closure C# makes first thing (newobj, stloc, then ldloc,
    // ldarg, stfld for each captured argument) ends: 0 for none. Every pass
    // runs it, whichever statement it skips.
    readonly Dictionary<MethodRef, int> _closureSetup = new();
    int ClosureSetupEnd(MethodRef method)
    {
        if (_closureSetup.TryGetValue(method, out int known))
            return known;
        Module m = method.M;
        var il = m.Pe.GetMethodBody(m.R.GetMethodDefinition(method.H).RelativeVirtualAddress).GetILReader();
        int end = 0;
        if (il.RemainingBytes > 5 && il.ReadByte() == (byte)ILOpCode.Newobj
            && world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32())).Def is { } made0 && ClosureModelled(DeclaringType(made0)))
        {
            static bool Local(ref BlobReader r, bool store)
            {
                int op = r.ReadByte();
                if (op is >= 0x06 and <= 0x09 && !store || op is >= 0x0a and <= 0x0d && store) return true;  // ldloc.n / stloc.n
                if (op == (store ? 0x13 : 0x11)) { r.ReadByte(); return true; }                         // stloc.s / ldloc.s
                return false;
            }
            if (Local(ref il, store: true))
            {
                end = il.Offset;
                while (il.RemainingBytes > 0)
                {
                    var r = il;
                    if (!Local(ref r, store: false))
                        break;
                    int op = r.ReadByte();
                    if (op is >= 0x02 and <= 0x05) { }                     // ldarg.n
                    else if (op == 0x0e) r.ReadByte();                     // ldarg.s
                    else break;
                    if (r.ReadByte() != (byte)ILOpCode.Stfld || !ClosureModelled(FieldOwner(FieldName(m, r.ReadInt32()))))
                        break;
                    il = r;
                    end = il.Offset;
                }
            }
        }
        return _closureSetup[method] = end;
    }

    // F# copies captured primary constructor arguments to the new
    // receiver before its first contract. These writes happen once, on
    // entry. Replaying them at exit would erase mutations by the body.
    int ConstructorSetupEnd(MethodRef method, int blockEnd)
    {
        var m = method.M;
        if (!m.IsFSharp || !IsCtor(method) || blockEnd < 13) return 0;
        var md = m.R.GetMethodDefinition(method.H);
        if (md.RelativeVirtualAddress == 0 || IsValueType(m, m.R.GetTypeDefinition(md.GetDeclaringType()))) return 0;
        var il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
        if (il.ReadByte() != (byte)ILOpCode.Ldarg_0 || (ILOpCode)il.ReadByte() is not (ILOpCode.Call or ILOpCode.Callvirt)
            || world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32())).Key != "System.Object::.ctor()Void")
            return 0;
        // F# emits a redundant load and pop of this after the base call.
        var peek = il;
        if (peek.ReadByte() == (byte)ILOpCode.Ldarg_0 && peek.ReadByte() == (byte)ILOpCode.Pop) il = peek;
        int end = 0;
        int count = md.DecodeSignature(new TypeText(m), null).ParameterTypes.Length;
        while (blockEnd - il.Offset >= 7 && il.ReadByte() == (byte)ILOpCode.Ldarg_0)
        {
            int arg = (ILOpCode)il.ReadByte() switch
            {
                ILOpCode.Ldarg_1 => 1, ILOpCode.Ldarg_2 => 2, ILOpCode.Ldarg_3 => 3,
                ILOpCode.Ldarg_s => il.ReadByte(),
                _ => -1
            };
            if (arg < 1 || arg > count || blockEnd - il.Offset < 5 || il.ReadByte() != (byte)ILOpCode.Stfld
                || FieldOwner(FieldName(m, il.ReadInt32())) != DeclaringType(method))
                break;
            end = il.Offset;
        }
        return end;
    }

    (List<(int From, int To, bool Clear)> Before, List<(int From, int To, int OldAt)> After, string? Problem) ContractParts(
        MethodRef method, List<OmittedEnsures>? guarantees = null)
    {
        if (guarantees == null && _contractParts.TryGetValue(method, out var known))
            return known;
        var before = new List<(int, int, bool)>();
        var after = new List<(int, int, int)>();
        string? problem = null;
        Module m = method.M;
        var md = m.R.GetMethodDefinition(method.H);
        int blockEnd = Contracts(method).BlockEnd;
        int setup = ConstructorSetupEnd(method, blockEnd);
        var throwGuards = _throwGuards.GetValueOrDefault(method);
        if (setup > 0) after.Add((0, setup, -1));
        // The block's instructions: where each starts, its stack effect, the
        // contract member it calls, the branch targets it has.
        var ins = new List<ContractInstruction>();
        var throws = new List<int>();
        // A result is available only at exit. A singleton can be stored
        // directly, but a call taking it can still read mutable state.
        var singletons = new HashSet<int>();
        var literals = new HashSet<int>();
        var switches = new HashSet<int>();
        var recordReads = new Dictionary<int, (int Start, string Owner)>();
        var leaves = new HashSet<int>();
        if (md.RelativeVirtualAddress != 0)
        {
            var il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
            il.Offset = setup;
            while (il.RemainingBytes > 0 && il.Offset < blockEnd)
            {
                int start = il.Offset;
                int op = il.ReadByte();
                if (op == 0xFE)
                    op = 0xFE00 | il.ReadByte();
                var code = (ILOpCode)op;
                int[] targets = [];
                bool closureField = false;
                string? contract = null;
                var emit = EmitCodes[unchecked((short)op)];
                int pops = Count(emit.StackBehaviourPop.ToString(), "Pop"), pushes = Count(emit.StackBehaviourPush.ToString(), "Push");
                if (InstructionEffects.CallSite((int)code))
                {
                    var callee = world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()));
                    pops = IlRules.CallPops(callee.Sig.ParameterTypes.Length, callee.HasThis, op);
                    pushes = IlRules.CallPushes(callee.Sig.ReturnType == "Void", op);
                    if (SingletonCase(callee)) singletons.Add(il.Offset);
                    if (callee.Key.StartsWith(ContractType, StringComparison.Ordinal))
                        contract = Short(callee.Key)[ContractType.Length..];
                    else if (callee.Key is Modifies or ReadOnlyMarker || ArgumentGuard(callee) || ZeroArgumentGuard(callee))
                        contract = "Requires"; // Evaluate guards and bounds only on entry.
                    else if (callee.Key == Permutation)
                    {
                        contract = "Ensures";
                        // Start before the first instruction of the method under proof.
                        if (method == _execution?.Method)
                            _countedByte ??= _s.Fresh("countedByte", 8);
                    }
                    // Prove.Assume is an Assume: on the way in only.
                    else if (callee.Key.StartsWith("Prove::Assume(", StringComparison.Ordinal))
                        contract = "Assume";
                    // Prove.Decreases, like a Requires: on entry and at calls.
                    else if (callee.Key.StartsWith("Prove::Decreases(", StringComparison.Ordinal))
                        contract = "Decreases";
                    // A call as a statement (nothing returned, or the value
                    // dropped) is one; a call inside a contract's expression
                    // is taken as reading only, as contract expressions must.
                    else if (!callee.Key.StartsWith("System.Object::.ctor", StringComparison.Ordinal)
                             && !callee.Key.StartsWith("Prove::", StringComparison.Ordinal)
                             // new X(...) as a statement (the object dropped) is
                             // one too: its constructor may write elsewhere.
                             && BlockRules.Statement(op, callee.Sig.ReturnType == "Void", NextIsPop(il)))
                        problem ??= $"a contract block with a statement that calls {Short(callee.Key)} (IL_{start:x4})";
                }
                else if (code is >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i8)
                {
                    il.Offset += OperandSize(code);
                    literals.Add(il.Offset);
                }
                else if (code == ILOpCode.Ldfld && m.IsFSharp && ins.Count != 0)
                {
                    string field = FieldName(m, il.ReadInt32());
                    // Only a direct argument read. The reference cannot be
                    // replaced by a preceding expression on another path.
                    var arg = il;
                    arg.Offset = ins[^1].Start;
                    if ((ILOpCode)arg.ReadByte() is >= ILOpCode.Ldarg_0 and <= ILOpCode.Ldarg_3)
                        recordReads[il.Offset] = (ins[^1].Start, FieldOwner(field));
                }
                else if (code == ILOpCode.Switch)
                {
                    switches.Add(start);
                    int n = IlDecoder.ReadSwitch(ref il, out int baseAt);
                    targets = Enumerable.Range(0, n).Select(_ => InstructionStream.Target(baseAt, il.ReadInt32(), il.Length)).ToArray();
                }
                else if (code.IsBranch())
                {
                    int delta = code.GetBranchOperandSize() == 1 ? il.ReadSByte() : il.ReadInt32();
                    targets = [InstructionStream.Target(il.Offset, delta, il.Length)];
                    if (code is ILOpCode.Br or ILOpCode.Br_s) leaves.Add(start);
                }
                // A verified delegate initializer has the stack effect of
                // its leading ldsfld and no user-visible write or pop.
                else if (code == ILOpCode.Ldsfld)
                {
                    int token = il.ReadInt32();
                    CachedDelegate(method, start, token, ref il, out _);
                }
                else if (code == ILOpCode.Stfld)
                    closureField = ClosureModelled(FieldOwner(FieldName(m, il.ReadInt32())));
                else
                    il.Offset += OperandSize(code);
                if (pops < 0 || pushes < 0)
                    problem ??= $"a contract block with {code}, whose stack effect isn't known";
                // A statement among the contract calls runs on one side of the
                // body only (or, skipped, on neither): one that writes memory
                // isn't modeled.
                // But the closure C# makes for a lambda (Contract.ForAll's),
                // which it fills with the captured arguments first thing
                // (ClosureSetupEnd). A captured local set later, in a part of
                // the block, is set on one side of the body: refused, as a
                // local would be (an Ensures wanting the value before needs
                // Contract.OldValue).
                if (code == ILOpCode.Stfld && closureField && start < ClosureSetupEnd(method))
                    closureField = false;
                else if (code == ILOpCode.Stfld && closureField)
                    problem ??= $"a contract block that sets a captured variable (IL_{start:x4}): for a value from before the body, use Contract.OldValue";
                else if (InstructionEffects.ContractWrite(op))
                    problem ??= $"a contract block with a statement that writes memory ({code} at IL_{start:x4})";
                // A throw, or a value dropped (`_ = 1 / D;`), beside an Ensures
                // is checked below.
                if (InstructionEffects.DroppedOrThrown((int)code))
                    throws.Add(start);
                if (code == ILOpCode.Throw && throwGuards?.ContainsValue(il.Offset) == true)
                    contract = "EndContractBlock";
                ins.Add(new(start, il.Offset, pops, pushes, contract, targets, leaves.Contains(start)));
            }
        }
        // A local set in one part of the block and read outside it would be
        // read where that part didn't run.
        var reads = new List<(int At, int Local)>();
        var stores = new List<(int At, int Local)>();
        if (md.RelativeVirtualAddress != 0)
        {
            var jumps = new List<(int At, int Target)>();
            var next = new Dictionary<int, int>();
            int previous = -1;
            bool afterClosure = false;
            var il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
            while (il.RemainingBytes > 0)
            {
                int at = il.Offset;
                int op = il.ReadByte();
                if (op == 0xFE)
                    op = 0xFE00 | il.ReadByte();
                var code = (ILOpCode)op;
                if (previous >= 0) next[previous] = at;
                previous = IlRules.FallsThrough(op) ? at : -1;
                // A lambda's closure: made once, at the start, and read by
                // the body too; not a value the block computes.
                bool wasAfterClosure = afterClosure;
                afterClosure = false;
                if (code == ILOpCode.Newobj)
                {
                    var made = world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()));
                    afterClosure = made.Def is not null && ClosureModelled(DeclaringType(made.Def));
                    continue;
                }
                int local = IlDecoder.ReadLocal(op, ref il);
                if (local >= 0)
                {
                    // Ignore the closure's own local stored right after construction.
                    int access = BlockRules.LocalAccess(op, wasAfterClosure);
                    if (access != 0)
                        (access > 0 ? stores : reads).Add((at, local));
                }
                else if (code == ILOpCode.Switch)
                {
                    int count = IlDecoder.ReadSwitch(ref il, out int baseAt);
                    for (int k = 0; k < count; k++)
                    {
                        int target = InstructionStream.Target(baseAt, il.ReadInt32(), il.Length);
                        jumps.Add((at, target));
                        BackIntoBlock(at, target);
                    }
                }
                else if (code.IsBranch())
                {
                    int delta = code.GetBranchOperandSize() == 1 ? il.ReadSByte() : il.ReadInt32();
                    int target = InstructionStream.Target(il.Offset, delta, il.Length);
                    jumps.Add((at, target));
                    if (!BlockRules.TailCandidate(op, at, target, blockEnd) || !TailJump(method, at))
                        BackIntoBlock(at, target);
                }
                else
                    il.Offset += OperandSize(code);
            }
            // The body jumping back into the block would run it again as if
            // on entry, its Requires assumed, not checked.
            void BackIntoBlock(int at, int target)
            {
                if (ControlFlow.ReturnsToContract(at, target, blockEnd))
                    problem ??= $"a branch from the body back into the contract block (IL_{at:x4} to IL_{target:x4})";
            }
            // The parts: each statement, from the end of the one before.
            var bounds = new List<(int From, int To, string Contract)>();
            int at0 = 0;
            foreach (var x in ins)
                if (BlockRules.Ends(x.Contract))
                {
                    bounds.Add((at0, x.End, x.Contract!));
                    at0 = x.End;
                }
            // No branch leaves [from, to) and none arrives after its start.
            bool Straight(int from, int to) =>
                !jumps.Any(j => j.At >= from && j.At < to || j.Target > from && j.Target <= to);
            // The body's reads that some path from the end of the block
            // reaches without storing the local first. Only those could see
            // what the block left in it.
            var guards = m.Pe.GetMethodBody(md.RelativeVirtualAddress).ExceptionRegions;
            var exposed = new Dictionary<(int, int), HashSet<int>>();
            HashSet<int> Exposed(int local, int from, int until)
            {
                if (exposed.TryGetValue((local, from), out var found)) return found;
                exposed[(local, from)] = found = [];
                var stops = stores.Where(st => st.Local == local).Select(st => st.At).ToHashSet();
                var uses = reads.Where(rd => rd.Local == local).Select(rd => rd.At).ToHashSet();
                var targets = jumps.ToLookup(j => j.At, j => j.Target);
                var seen = new HashSet<int>();
                var pending = new Stack<int>([from]);
                while (pending.TryPop(out int pc))
                {
                    // A jump into the block is a tail call or refused above.
                    if (pc < from || pc >= until || !seen.Add(pc) || stops.Contains(pc)) continue;
                    if (uses.Contains(pc)) found.Add(pc);
                    if (next.TryGetValue(pc, out int following)) pending.Push(following);
                    foreach (int target in targets[pc]) pending.Push(target);
                    // A handler can start anywhere in its region.
                    foreach (var guard in guards)
                        if (pc >= guard.TryOffset && pc < guard.TryOffset + guard.TryLength)
                        {
                            pending.Push(guard.HandlerOffset);
                            if (guard.Kind == ExceptionRegionKind.Filter) pending.Push(guard.FilterOffset);
                        }
                }
                return found;
            }
            // A read that always follows a store in its own statement, or
            // in the body. The body cannot jump back into the block.
            bool Follows(int local, int at)
            {
                // A compiler can reuse a Result temporary for a second match
                // in the body, with branches before and after the new store.
                if (at >= blockEnd)
                    return stores.Any(st => st.Local == local && st.At >= blockEnd && st.At < at && Straight(st.At, at)) ||
                        !Exposed(local, blockEnd, int.MaxValue).Contains(at);
                var own = bounds.FirstOrDefault(b => at >= b.From && at < b.To);
                return own.Contract != null && !Exposed(local, own.From, own.To).Contains(at);
            }
            // A value computed from Contract.Result exists after the body
            // only, so a local that holds one was never meant to keep a
            // value from entry. Follow the stack through the block, forward
            // branches included, until no further store qualifies.
            var late = new HashSet<int>();
            bool LateLocal(int local) =>
                stores.Any(st => st.Local == local && st.At < blockEnd) &&
                stores.All(st => st.Local != local || st.At >= blockEnd || late.Contains(st.At));
            for (bool grew = true, lost = false; grew && !lost;)
            {
                grew = false;
                var stack = new List<bool>();
                var arriving = new Dictionary<int, List<bool>>();
                bool reached = true;
                bool Join(List<bool> into, List<bool> other)
                {
                    if (into.Count != other.Count) return false;
                    for (int k = 0; k < into.Count; k++) into[k] &= other[k];
                    return true;
                }
                foreach (var x in ins)
                {
                    if (arriving.Remove(x.Start, out var entering))
                    {
                        if (!reached) stack = entering;
                        else if (!Join(stack, entering)) { lost = true; break; }
                        reached = true;
                    }
                    if (!reached || x.Pops < 0 || x.Pushes < 0 || stack.Count < x.Pops) { lost = true; break; }
                    bool fromResult = false;
                    for (int k = 0; k < x.Pops; k++)
                    {
                        fromResult |= stack[^1];
                        stack.RemoveAt(stack.Count - 1);
                    }
                    if (fromResult && stores.Any(st => st.At == x.Start)) grew |= late.Add(x.Start);
                    bool value = fromResult || x.Contract == "Result" ||
                        reads.Any(rd => rd.At == x.Start && LateLocal(rd.Local));
                    for (int k = 0; k < x.Pushes; k++) stack.Add(value);
                    foreach (int target in x.Targets)
                        if (target <= x.Start) lost = true;
                        else if (!arriving.TryGetValue(target, out var waiting)) arriving[target] = [.. stack];
                        else if (!Join(waiting, stack)) lost = true;
                    if (lost) break;
                    reached = !leaves.Contains(x.Start);
                }
                if (lost) late.Clear();
            }
            // F# compares a union value through temporaries and may use the
            // same slots again in the next statement and in the body. In
            // the block such a local only ever holds a value that is fixed
            // or comes from the result.
            // A switch can write one literal per arm. F# may spill the
            // other operand of an equality after computing its Result side.
            // Only accept values unchanged by moving to the post-state.
            bool StableOperand(int at)
            {
                var part = bounds.FirstOrDefault(b => at >= b.From && at < b.To);
                if (part.Contract != "Ensures" || !ins.Any(x => x.Start >= part.From && x.Start < at && x.Contract == "Result"))
                    return false;
                if (literals.Contains(at))
                    return switches.Any(pc => pc >= part.From && pc < at) && !jumps.Any(j => j.Target == at);
                return recordReads.TryGetValue(at, out var read) && Straight(read.Start, at) &&
                    RecordState(read.Owner) && ImmutableGraph(read.Owner);
            }
            bool Temporary(int local) =>
                stores.All(st => st.Local != local || st.At >= blockEnd || late.Contains(st.At) || StableOperand(st.At) ||
                    singletons.Contains(st.At) && !jumps.Any(j => j.Target == st.At)) &&
                reads.All(rd => rd.Local != local || Follows(local, rd.At));
            foreach (var (at, l) in stores.Where(st => st.At < blockEnd))
            {
                if (Temporary(l)) continue;
                // `row.Cells.Length` keeps the ImmutableArray in a local to
                // call it, and the body can use that local for a value of
                // its own. Nothing reads this one after its statement.
                if (bounds.FirstOrDefault(b => at >= b.From && at < b.To).Contract == "Requires" &&
                    reads.All(rd => rd.Local != l || Follows(l, rd.At))) continue;
                var part = bounds.FirstOrDefault(b => at >= b.From && at < b.To);
                if (reads.Any(rd => ControlFlow.EscapesClause(l, rd.Local, rd.At, part.From, part.To)))
                    problem ??= $"a contract block that sets local {l} for code outside its statement (IL_{at:x4})";
                // An Ensures part runs after the body only: a local set in it
                // (`int before = a.Balance;` just before the Ensures, in IL
                // one part) would be set from the memory the body left, not
                // the memory it was meant to keep. Contract.OldValue keeps
                // that one.
                else if (part.Contract == "Ensures")
                    problem ??= $"a contract block that sets local {l} beside an Ensures, where it would be set after the body (IL_{at:x4}): use Contract.OldValue";
            }
        }
        // A branch from one statement of the block into another would be
        // cut when a pass skips one of them: the guard of an Ensures lost,
        // its check skipped.
        {
            var ends = ins.Where(x => BlockRules.Ends(x.Contract))
                .Select(x => x.End).ToList();
            int PartOf(int offset) => ends.Count(e => e <= offset);
            foreach (var x in ins)
                foreach (int t in x.Targets)
                    if (throwGuards?.GetValueOrDefault(x.Start, -1) != t && ControlFlow.CrossesClause(t, setup, PartOf(x.Start), PartOf(t)))
                        problem ??= $"a contract block with a branch from one statement into another (IL_{x.Start:x4} to IL_{t:x4})";
            // A throw, or a value computed and dropped, beside an Ensures
            // would be skipped on entry, where it speaks (a division by a
            // zero D), and run after the body, where it doesn't.
            var kinds = ins.Where(x => BlockRules.Ends(x.Contract))
                .Select(x => x.Contract).ToList();
            foreach (int at in throws)
                if (PartOf(at) < kinds.Count && kinds[PartOf(at)] == "Ensures")
                    problem ??= $"a contract block with a throw or a dropped value beside an Ensures, run after the body only (IL_{at:x4})";
        }
        // Each statement of the block ends with a call to Contract: the
        // part since the one before is that call's argument.
        int from = setup;
        for (int k = 0; k < ins.Count; k++)
        {
            string? c = ins[k].Contract;
            // Requires, Assume and Assert speak of the memory before the body,
            // and so does the if-throw before EndContractBlock (the old way
            // of writing a Requires).
            if (BlockRules.Entry(c))
                after.Add((from, ins[k].End, -1));
            if (c is "Ensures")
            {
                guarantees?.Add(new(method, from, ins[k].Start, ins[k].End));
                // Discover result references statically. A short-circuit
                // branch can hide every read on one alias arrangement.
                if (method == _execution?.Method && _resultSite == null)
                {
                    _firstEnsures ??= ins[k].Start;
                    for (int j = k - 1; j >= 0 && ins[j].Start >= from; j--)
                        if (ins[j].Contract == "Result") _resultSite = ins[j].Start;
                }
                // The operands of its OldValue calls, found by their stack
                // effect, back from each call: one value made.
                var operands = new List<(int From, int To, int CallEnd)>();
                for (int j = k - 1; j >= 0 && ins[j].Start >= from; j--)
                {
                    if (ins[j].Contract != "OldValue")
                        continue;
                    int opFrom = OperandStart(ins, j, from), opTo = ins[j].Start;
                    if (opFrom < 0)
                    {
                        problem ??= "a Contract.OldValue without a self-contained operand";
                        continue;
                    }
                    // OldValue and the rest of its Ensures run on different
                    // passes. Even a singleton temporary needs its store on
                    // the pass where it is read.
                    bool InOperand(int pc) => pc >= opFrom && pc < opTo;
                    foreach (var rd in reads.Where(rd => rd.At >= from && rd.At < ins[k].Start))
                        if (stores.Any(st => st.Local == rd.Local && st.At >= from && st.At < rd.At &&
                            InOperand(st.At) != InOperand(rd.At)))
                            problem ??= $"a contract block that shares local {rd.Local} across a Contract.OldValue operand (IL_{rd.At:x4})";
                    operands.Add((opFrom, opTo, ins[j].End));
                }
                foreach (var o in operands)
                    after.Add((o.From, o.CallEnd, o.To));
                // The pass before: the statement but its operands (and their
                // OldValue calls, which keep the values).
                int at = from;
                foreach (var o in operands.OrderBy(o => o.From))
                {
                    if (o.From > at)
                        before.Add((at, o.From, false));
                    at = BlockRules.Resume(at, o.CallEnd);
                }
                before.Add((at, ins[k].End, true));
            }
            if (BlockRules.Ends(c))
                from = ins[k].End;
        }
        return _contractParts[method] = (before, after, problem);

        // A copy reads ahead: the reader itself stays where it is.
        static bool NextIsPop(BlobReader r) => r.RemainingBytes > 0 && r.ReadByte() == (byte)ILOpCode.Pop;

        static int Count(string behaviour, string word)
            => behaviour.StartsWith("Var", StringComparison.Ordinal) ? -1
               : behaviour.EndsWith('0') ? 0 : behaviour.Split('_').Length;
    }

    static readonly Dictionary<short, System.Reflection.Emit.OpCode> EmitCodes =
        typeof(System.Reflection.Emit.OpCodes).GetFields(BindingFlags.Public | BindingFlags.Static)
            .Select(fi => (System.Reflection.Emit.OpCode)fi.GetValue(null)!).ToDictionary(o => o.Value);

    // Each call and newobj in a method's IL: the callee (null for one
    // the check can't resolve, such as a name two assemblies define), the
    // offset after it.
    IEnumerable<(Callee? Target, int End)> Calls(Module m, BlobReader il, MethodRef? method = null,
        Func<EntityHandle, Callee?>? resolve = null, bool includePointers = false)
    {
        bool record = method != null && world.Editor?.Begin(method) == true;
        il.Offset = 0;
        while (il.RemainingBytes > 0)
        {
            int pc = il.Offset;
            int op = il.ReadByte();
            if (op == 0xFE)
                op = 0xFE00 | il.ReadByte();
            var code = (ILOpCode)op;
            if (InstructionEffects.CallSite((int)code) || includePointers && InstructionEffects.MethodPointer((int)code))
            {
                var token = MetadataTokens.EntityHandle(il.ReadInt32());
                Callee? target;
                try { target = resolve == null ? world.Resolve(m, token) : resolve(token); }
                catch (Unsupported) when (!includePointers) { target = null; }
                if (includePointers && InstructionEffects.MethodPointer((int)code) && target?.Def == null)
                    throw new Unsupported("[AssumeContract] cannot inspect a callback in a scoped summary");
                if (record && target != null && method != null) world.Editor?.Add(method, pc, target);
                yield return (target, il.Offset);
                continue;
            }
            if (code == ILOpCode.Switch)
            {
                IlDecoder.SkipSwitch(ref il);
                continue;
            }
            il.Offset += OperandSize(code);
        }
    }

    // A field read or a call (including newobj) can run a static
    // constructor first. It has no arguments, so if it reaches only
    // its own statics and fresh objects it can't change caller memory.
    bool LocalInitialization(string type, int depth) =>
        world.Types.GetValueOrDefault(OpenName(type)) is { } owner && LocalInitialization(owner.M, owner.H, depth);

    // A resolved method already identifies its declaring type, even when
    // another assembly defines a type with the same name.
    bool LocalInitialization(Module m, TypeDefinitionHandle owner, int depth)
    {
        try { return CctorOf(m, owner) is not { } c || ReachesOnlyArguments(c, depth + 1); }
        catch (Unsupported) { return false; }
    }

    // Could a call to this method change memory the caller can see (a
    // static, or bytes through a ref or span)? The IL of the method and of
    // everything it calls is read; anything not read (no IL, a virtual
    // call, a call too deep) counts as yes.
    // A verified Modifies frame covers stores through references, but not
    // static state or external effects such as console output. For purity
    // we also need to know whether the latter can occur independently.
    readonly Dictionary<(MethodRef, bool OutsideFrame), bool> _writes = new();
    readonly Dictionary<MethodRef, string> _predicateWriteReasons = new();
    // A throw partway leaves no method marked as being worked out: that
    // mark means "writes nothing" to a later question.
    bool WritesMemory(MethodRef method, int depth = 0, bool outsideFrame = false, bool predicate = false)
    {
        try { return WritesMemoryOf(method, depth, outsideFrame, predicate); }
        catch { _writing.Remove((method, outsideFrame)); throw; }
    }

    bool WritesMemoryOf(MethodRef method, int depth, bool outsideFrame, bool predicate)
    {
        if (!predicate && _writes.TryGetValue((method, outsideFrame), out bool known))
            return known;
        if (depth > MaxDepth)
            return true;
        // Reached again while working it out (recursion): no write of its
        // own, the least answer (a cycle of calls writes nothing that its
        // other instructions don't). Only the first method's answer is kept
        // from that guess (see below): the ones on the cycle depend on it.
        if (!_writing.Add((method, outsideFrame)))
            return false;
        Module m = method.M;
        var md = m.R.GetMethodDefinition(method.H);
        // A static method, an instance constructor or a value type's
        // instance method can trigger type initialization on entry.
        bool initializes = (md.Attributes & MethodAttributes.Static) != 0 || IsCtor(method)
            || IsValueType(m, m.R.GetTypeDefinition(md.GetDeclaringType()));
        bool writes = md.RelativeVirtualAddress == 0 || initializes && !LocalInitialization(m, md.GetDeclaringType(), depth);
        if (writes && md.RelativeVirtualAddress != 0 && m.IsFSharp)
            _predicateWriteReasons[method] = "cannot rule out writes in the static constructor of " + DeclaringType(method);
        if (!writes)
        {
            var il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
            var landings = BranchTargets(il);
            int op = 0, before = 0, opAt = -1;
            while (!writes && il.RemainingBytes > 0)
            {
                // A record's == or != with null as one operand, on every way
                // there (no branch lands between): a null test. `x == null`
                // loads null last; `null == x` first, then a plain load.
                bool plainLoad = IlRules.PlainLoad(op);
                bool afterNull = !landings.Contains(il.Offset)
                    && (op == (int)ILOpCode.Ldnull || before == (int)ILOpCode.Ldnull && plainLoad && !landings.Contains(opAt));
                before = op;
                opAt = il.Offset;
                op = il.ReadByte();
                if (op == 0xFE)
                    op = 0xFE00 | il.ReadByte();
                var code = (ILOpCode)op;
                switch (code)
                {
                    case ILOpCode.Ldsfld:
                    {
                        string field = FieldName(m, il.ReadInt32());
                        writes = field != "System.String::Empty" && !ImmutableEmpty(field) && !LocalInitialization(FieldOwner(field), depth);
                        continue;
                    }
                    case ILOpCode.Ldsflda:
                        writes = !ImmutableEmpty(FieldName(m, il.ReadInt32()));
                        continue;
                    case ILOpCode.Stsfld or ILOpCode.Calli or ILOpCode.Jmp:
                        writes = true;
                        continue;
                    case ILOpCode.Stobj or ILOpCode.Cpblk or ILOpCode.Initblk
                        or ILOpCode.Stind_i or ILOpCode.Stind_i1 or ILOpCode.Stind_i2 or ILOpCode.Stind_i4
                        or ILOpCode.Stind_i8 or ILOpCode.Stind_r4 or ILOpCode.Stind_r8 or ILOpCode.Stind_ref
                        or ILOpCode.Stelem or ILOpCode.Stelem_i or ILOpCode.Stelem_i1 or ILOpCode.Stelem_i2
                        or ILOpCode.Stelem_i4 or ILOpCode.Stelem_i8 or ILOpCode.Stelem_r4 or ILOpCode.Stelem_r8
                        or ILOpCode.Stelem_ref
                        or ILOpCode.Initobj or ILOpCode.Cpobj:
                        if (outsideFrame) break;
                        writes = true;
                        continue;
                    // A lambda's closure is no memory (Closure): filling it
                    // writes nothing anyone else sees.
                    case ILOpCode.Stfld:
                    {
                        if (outsideFrame) break;
                        string written = FieldName(m, il.ReadInt32());
                        writes = !ClosureModelled(written[..written.LastIndexOf("::", StringComparison.Ordinal)]);
                    }
                        continue;
                    case ILOpCode.Callvirt:
                    {
                        // C# calls every instance method with callvirt (for
                        // its null check): one no override can replace is
                        // followed like a call, one on a closed hierarchy by
                        // each override; another may run anything.
                        var callee = world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()));
                        // In a range predicate, ListMember checks the receiver
                        // on every path. Never cache that permission for other calls.
                        if (predicate && ListViewGetter(callee))
                        {
                            RequireFrameworkMember(callee);
                            continue;
                        }
                        if (ImmutableEffectFree(callee)) continue;
                        // Execution refuses a collection with unknown code.
                        if (IterationCall(callee.Key))
                        {
                            RequireFrameworkMember(callee);
                            continue;
                        }
                        writes = !ModelledStringMember(callee) && !TimeExpression(callee, code) && !ConcreteListRead(callee) && !ListRead(callee) && !CollectionRead(callee)
                            && !DictionaryRead(callee) && !PureMapOperation(callee) && (callee.Def is null
                            || Targets(callee) is not { } targets || targets.Any(t => WritesMemory(t, depth + 1, outsideFrame)));
                        if (writes && callee.Def == null) _predicateWriteReasons[method] = "a call to " + callee.Key + ", not in the assemblies given";
                        continue;
                    }
                    case ILOpCode.Call or ILOpCode.Newobj:
                    {
                        // A constructor writes its new object, which is no
                        // one else's, and maybe statics: followed like a call.
                        var callee = world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()));
                        if (code == ILOpCode.Call && (ZeroSpanQuery(callee) || ZeroArraySpan(callee)))
                            continue;
                        if (ImmutableEffectFree(callee)) continue;
                        if (code == ILOpCode.Call && (ReadOnlyProjection(callee, predicate) || IterationCall(callee.Key)))
                        {
                            RequireFrameworkMember(callee);
                            continue;
                        }
                        if (PureMapOperation(callee))
                            continue;
                        if (callee.Def is not null && RecordEquality(callee.Def) && (afterNull || !RecordFieldsWrite(callee.Def)))
                            continue;
                        // A lambda's closure and its delegate: no memory.
                        if (code == ILOpCode.Newobj && (callee.Def is not null && ClosureModelled(DeclaringType(callee.Def))
                                                        || IsDelegateCtor(callee.Key, strict: true)))
                        {
                            writes = callee.Def is not null && !LocalInitialization(DeclaringType(callee.Def), depth);
                            continue;
                        }
                        if (callee.Key.StartsWith(ContractType, StringComparison.Ordinal)
                            || callee.Key.StartsWith("System.Diagnostics.Debug::", StringComparison.Ordinal)
                            || callee.Key.StartsWith("Prove::", StringComparison.Ordinal)
                            || ModelledArgumentGuard(callee)
                            || ModelledStringMember(callee) || TimeExpression(callee, code) || ConcreteListRead(callee) || CollectionRead(callee) || FloatPredicate(callee)
                            || SingleToInt32Bits(callee) || DecimalComparison(callee)
                            || ListRead(callee) || DictionaryRead(callee) || DecimalExpression(callee, code))
                            continue;
                        writes = callee.Def is null || WritesMemory(callee.Def, depth + 1, outsideFrame);
                        if (callee.Def is null) _predicateWriteReasons[method] = "a call to " + callee.Key + ", not in the assemblies given";
                        else if (writes && _predicateWriteReasons.TryGetValue(callee.Def, out string? unread))
                            _predicateWriteReasons[method] = unread;
                        continue;
                    }
                    case ILOpCode.Switch:
                    {
                        IlDecoder.SkipSwitch(ref il);
                        continue;
                    }
                }
                il.Offset += OperandSize(code);
            }
        }
        _writing.Remove((method, outsideFrame));
        if (!predicate && (_writing.Count == 0 || writes))
            _writes[(method, outsideFrame)] = writes;
        return writes;
    }
    readonly HashSet<(MethodRef, bool OutsideFrame)> _writing = new();

    // Memory after a call that may have written it: anything, but literals.
    int _havocs;
    ImmutableDictionary<int, string> Havoc(ImmutableDictionary<int, string> mem, bool loop = false, bool keepRecords = false, bool call = false)
    {
        // Objects first met in a field too; and a field may now hold any
        // object made so far.
        _escapedAll = true;
        var before = mem;
        foreach (int region in mem.Keys.Union(_poolMem.Keys).ToList())
        {
            // A call cannot overwrite an unexposed stack slot. Still forget
            // the value at loop heads, where the caller may assign it.
            // Neither an external await nor an ordinary heap write can
            // reach the proof's private model stores and call counters.
            if (_modelRegions.Contains(region) || _constantMem.ContainsKey(region) || call && _privateTickSlots.Contains(region)) continue;
            // Losing the callee's write paths does not give it a setter on
            // an immutable F# record. Do not extend this to constructors,
            // loop heads, mutable children or address-exposed fields.
            if (keepRecords && _regions[region] is { IsObject: true, Fields: { } layout }
                && RecordState(layout.Type) && ImmutableGraph(layout.Type)) continue;
            mem = mem.SetItem(region, _unknownTables.TryGetValue(region, out var table)
                ? table() : UnknownObject(region));
        }
        return KeepIterators(before, mem);
    }

    // Memory after a call that writes memory: when it can reach only the
    // objects passed to it (ReachesOnlyArguments), discard facts about
    // writable arguments only. Unknown reachability still requires Havoc.
    ImmutableDictionary<int, string> HavocReached(ImmutableDictionary<int, string> mem, Val[] args, MethodRef callee) =>
        KeepIterators(mem, ForgetReached(mem, args, callee));

    ImmutableDictionary<int, string> ForgetReached(ImmutableDictionary<int, string> mem, Val[] args, MethodRef callee)
    {
        ImmutableDictionary<int, string> UnknownWrites() => Havoc(mem, keepRecords: !IsCtor(callee), call: true);
        if (SharedCallFrame(mem, args, callee) is { } sharedFrame) return sharedFrame;
        HashSet<int>? reached;
        // What can't be decided (a call Resolve refuses, a type not laid
        // out) is the old answer: every object.
        bool needsPaths;
        try
        {
            reached = WritableRoots(args, callee, out needsPaths);
            if (reached == null || !ReachesOnlyArguments(callee)) return UnknownWrites();
        }
        catch (Unsupported) { return UnknownWrites(); }
        if ((needsPaths || reached.Count != 0) && FieldFrame(mem, args, callee, reached) is { } fields)
            return fields;
        // Forgetting just the parents would miss writes to shared children.
        if (needsPaths) return UnknownWrites();
        foreach (int k in reached)
            if (!_constantMem.ContainsKey(k))
                mem = mem.SetItem(k, UnknownObject(k));
        return mem;
    }

    // With nested references these are roots only. A complete field
    // summary must establish every path to a write before we can use them.
    HashSet<int>? WritableRoots(Val[] args, MethodRef callee, out bool needsPaths)
    {
        needsPaths = false;
        // A struct passed by value is its bytes (a number here): one that
        // holds an object leads to it. So does a type parameter's.
        var md = callee.M.R.GetMethodDefinition(callee.H);
        // A pointer or native int may be an address of anything.
        var parameters = md.DecodeSignature(new TypeText(callee.M), null).ParameterTypes;
        foreach (string pt in parameters)
            if (pt.Contains('!') || pt.EndsWith('*') || Primitive(pt) is "IntPtr" or "UIntPtr"
                || SlotOf(pt) is { Kind: 's', Type: not null } ps && !world.Enums.ContainsKey(ps.Type) && HoldsObjects(ps.Type))
                return null;
        // An object leads to no other when its type has only number fields.
        // (A derived class's fields are reached only through a cast to it,
        // which ReachesOnlyArguments checks the same way.)
        bool Closed(int k) => _regions[k].IsObject && _regions[k].Fields is { } l && ListElem(l.Type) is null && NumbersOnly(l.Type);
        var reached = new HashSet<int>();
        for (int i = 0; i < args.Length; i++)
        {
            Val a = args[i];
            if (a is null || a.IsNullLiteral)
                continue;
            if (a.List != null || a.Case != null || a.Some != null || a.Choice != null)
            {
                int index = i - (args.Length - parameters.Length);
                if (index < 0 || OpenName(parameters[index]) is not (OptionType or ValueOptionType or ResultType or ListType))
                    return null;
                if (ImmutableGraph(parameters[index])) continue;
                // A list has no writable region of its own. Even with no
                // other arguments, require a complete summary of element
                // writes or forget all writable memory, including aliases.
                if (a.List == null || OpenName(parameters[index]) != ListType ||
                    !ReferenceListElement(FunctionalTypes(parameters[index])[0])) return null;
                needsPaths = true;
                continue;
            }
            // A number has its bits; anything else here (one of two arrays,
            // "mixed") may be memory.
            if (a.Obj is null && a.Ref is null && a.Span is null && a.Del is null && a.Clo is null && a.Held is null)
            {
                if (a.Width > 0)
                    continue;
                return null;
            }
            // A string: memory no one writes.
            if (a.Span is { } sp && _stringMem.Contains(sp.Mem) && a.Ref is null)
                continue;
            if (a.Del is not null || a.Clo is not null || a.Held is not null || a.Span is not null || a.Obj?.Beyond is not null)
                return null;
            if (a.Ref is { } at && at.Mem != EmptyRegion() && !_regions[at.Mem].IsObject)
                return null;
            foreach (int k in ObjectRegions(a))
            {
                // A constructor is still allowed to write its receiver.
                if (!IsCtor(callee) && _regions[k] is { IsObject: true, Fields: { } layout }
                    && ImmutableGraph(layout.Type))
                    continue;
                if (!Closed(k))
                {
                    if (_regions[k] is not { IsObject: true, Fields: { } owner } || !IsSealed(owner.Type) ||
                        !owner.Fields.Any(field => field.Slot.Kind == 'o')) return null;
                    needsPaths = true;
                }
                reached.Add(k);
            }
        }
        return reached;
    }

    // Can a method (and everything it calls) reach no memory but what its
    // arguments lead to, and objects it makes? Statics: only a number, or an
    // object no one can change (ImmutableGraph), is read; a static constructor
    // may also read and store its own type's; F#'s init@ may be set. Every
    // static constructor it may run is read too. No write through a pointer
    // or ref (stind, stobj, cpblk, initobj but a local's), no reference
    // stored outside a known fresh object, no address made from a number or read from
    // memory, no override that may run, every call's IL read. Anything not
    // read counts as no.
    readonly Dictionary<MethodRef, bool> _onlyArgs = new();
    readonly HashSet<MethodRef> _onlyArgsWorking = new();
    int _onlyArgsCut, _onlyArgsRecursed;
    bool ReachesOnlyArguments(MethodRef method, int depth = 0)
    {
        try { return ReachesOnlyArgumentsOf(method, depth); }
        catch { _onlyArgsWorking.Remove(method); throw; }
    }

    bool ReachesOnlyArgumentsOf(MethodRef method, int depth)
    {
        if (_onlyArgs.TryGetValue(method, out bool known))
            return known;
        // Too deep: no, but not kept (asked from nearer, it may be yes).
        if (depth > MaxDepth)
        {
            _onlyArgsCut++;
            return false;
        }
        // Reached again (recursion): the most answer, as WritesMemory's least.
        if (!_onlyArgsWorking.Add(method))
        {
            _onlyArgsRecursed++;
            return true;
        }
        int cutBefore = _onlyArgsCut, recursedBefore = _onlyArgsRecursed;
        bool only = ScanArgumentAccess(method, depth);
        _onlyArgsWorking.Remove(method);
        // Kept when it didn't hang on a guess (a recursion's yes) or the
        // depth limit's no.
        if ((_onlyArgsWorking.Count == 0 || !only || _onlyArgsRecursed == recursedBefore) && _onlyArgsCut == cutBefore)
            _onlyArgs[method] = only;
        return only;
    }

    // A publication is checked separately, never cached as an ordinary
    // argument-only call. The caller must apply its reference store too.
    bool ScanArgumentAccess(MethodRef method, int depth, WriteSummary? publishing = null)
    {
        bool TrackedStore(int pc) => (publishing ?? FieldWrites(method, depth))?.TrackedStores.Contains(pc) == true;
        Module m = method.M;
        var md = m.R.GetMethodDefinition(method.H);
        // An [Intrinsic]'s IL isn't what runs (Interlocked's calls itself).
        bool only = md.RelativeVirtualAddress != 0 && !m.HasAttribute(method.H, "IntrinsicAttribute");
        // A static constructor keeps its own type's statics (it runs once,
        // before they are read): it may store them and read them back.
        bool cctor = m.R.GetString(md.Name) == ".cctor";
        string own = m.TypeName(md.GetDeclaringType());
        bool Own(string field) => cctor && field.StartsWith(own + "::", StringComparison.Ordinal) && field.IndexOf("::", own.Length + 2, StringComparison.Ordinal) < 0;
        // Touching a type may run its static constructor first, which may
        // write anything: it is read too.
        // (A generic type's, by its open name; one not read: no.)
        bool Touches(string type) => cctor && OpenName(type) == own || LocalInitialization(type, depth);
        // Its own type's too: the first call may run it.
        only = only && Touches(own);
        if (only)
        {
            var il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
            var landings = BranchTargets(il);
            // Skip only a complete literal built in fresh storage. Still
            // inspect the store to its owning field and all other effects.
            var literals = cctor && m.IsFSharp && own.StartsWith("<StartupCode$", StringComparison.Ordinal)
                && landings.Count == 0 && m.Pe.GetMethodBody(md.RelativeVirtualAddress).ExceptionRegions.Length == 0
                ? StartupCollections(m, md.GetDeclaringType(), method.H, il) : null;
            int prev = 0;
            while (only && il.RemainingBytes > 0)
            {
                if (literals != null && literals.TryGetValue(il.Offset, out int store)) il.Offset = store;
                int at = il.Offset;
                int op = il.ReadByte();
                if (op == 0xFE)
                    op = 0xFE00 | il.ReadByte();
                var code = (ILOpCode)op;
                int before = prev;
                prev = op;
                switch (code)
                {
                    case ILOpCode.Ldsfld or ILOpCode.Stsfld or ILOpCode.Ldsflda:
                    {
                        // A number, or an object no one can change (F#'s
                        // union case without fields, a shared singleton);
                        // a static constructor's own, any.
                        int token = il.ReadInt32();
                        string field = FieldName(m, token);
                        string? t = FieldTypeOf(m, token);
                        // (F#'s module initializer sets a startup class's
                        // init@, which nothing reads: no write.)
                        only = Own(field) && code != ILOpCode.Ldsflda
                            || code == ILOpCode.Ldsfld && field == "System.String::Empty" || code != ILOpCode.Stsfld && ImmutableEmpty(field)
                            || code != ILOpCode.Ldsflda && field.StartsWith("<StartupCode$", StringComparison.Ordinal) && field.EndsWith("::init@", StringComparison.Ordinal)
                               && Touches(field[..field.LastIndexOf("::", StringComparison.Ordinal)])
                            || code == ILOpCode.Ldsfld && t is not null && ImmutableGraph(t) && Touches(field[..field.LastIndexOf("::", StringComparison.Ordinal)]);
                        continue;
                    }
                    // A pointer or native int read from a field may be the
                    // address of anything.
                    case ILOpCode.Ldfld or ILOpCode.Ldflda:
                    {
                        string? t = FieldTypeOf(m, il.ReadInt32());
                        only = t is not null && !t.EndsWith('*') && Primitive(t) is not ("IntPtr" or "UIntPtr");
                        continue;
                    }
                    // A reference store is safe only when the field analysis
                    // accounted for this exact instruction and its receiver.
                    case ILOpCode.Stfld:
                    {
                        int token = il.ReadInt32();
                        if (!IsCtor(method) && world.AutoInitFields.Contains(FieldName(m, token)))
                        {
                            only = false;
                            continue;
                        }
                        string? t = FieldTypeOf(m, token);
                        try
                        {
                            only = t is not null && !t.EndsWith('*') && Primitive(t) is not ("IntPtr" or "UIntPtr")
                                && (world.Enums.ContainsKey(t) || Primitive(t) == "String" || SlotOf(t) is { Kind: 's' } fs && (fs.Type is null or "Boolean" || world.Enums.ContainsKey(fs.Type) || !HoldsObjects(fs.Type)));
                        }
                        catch (Unsupported) { only = false; }
                        if (!only) only = TrackedStore(at);
                        continue;
                    }
                    case ILOpCode.Stobj or ILOpCode.Cpblk or ILOpCode.Initblk or ILOpCode.Cpobj
                        or ILOpCode.Stind_i or ILOpCode.Stind_i1 or ILOpCode.Stind_i2 or ILOpCode.Stind_i4
                        or ILOpCode.Stind_i8 or ILOpCode.Stind_r4 or ILOpCode.Stind_r8 or ILOpCode.Stind_ref
                        or ILOpCode.Calli or ILOpCode.Localloc or ILOpCode.Jmp
                        or ILOpCode.Stelem or ILOpCode.Stelem_ref
                        // an object read through an address (a nint field's)
                        or ILOpCode.Ldind_ref or ILOpCode.Ldobj or ILOpCode.Refanyval or ILOpCode.Mkrefany
                        or ILOpCode.Ldind_i or ILOpCode.Ldelem_i
                        // a number made an address
                        or ILOpCode.Conv_i or ILOpCode.Conv_u or ILOpCode.Conv_ovf_i or ILOpCode.Conv_ovf_u
                        or ILOpCode.Conv_ovf_i_un or ILOpCode.Conv_ovf_u_un:
                        only = false;
                        continue;
                    // A local's address on every way here (no branch lands
                    // on it).
                    case ILOpCode.Initobj:
                        only = before is (int)ILOpCode.Ldloca_s or (int)ILOpCode.Ldloca && !landings.Contains(at);
                        il.Offset += 4;
                        continue;
                    // A cast may reach a derived class's fields: only to a
                    // type with numbers alone (F#'s union cases, say).
                    case ILOpCode.Isinst or ILOpCode.Castclass or ILOpCode.Unbox_any or ILOpCode.Unbox:
                    {
                        string target = m.TypeName(MetadataTokens.EntityHandle(il.ReadInt32()));
                        try { only = !target.Contains('!') && (world.Enums.ContainsKey(target) || SlotOf(target) is { Kind: 's', Type: null } || NumbersOnly(target)); }
                        catch (Unsupported) { only = false; }
                        continue;
                    }
                    case ILOpCode.Callvirt:
                    {
                        var callee = world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()));
                        if (ModelledStringMember(callee) || ReadsFunctionalValue(callee))
                            continue;
                        // One an override may replace runs code whose
                        // object's fields the caller can't see: no.
                        only = callee.Def is not null && !Overridable(callee.Def) &&
                            (ReachesOnlyArguments(callee.Def, depth + 1) || TrackedStore(at))
                            && Touches(DeclaringType(callee.Def));
                        continue;
                    }
                    case ILOpCode.Call or ILOpCode.Newobj:
                    {
                        var callee = world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()));
                        // The contract calls run nothing (a ForAll or Exists
                        // runs its lambda: no); a delegate is made only, and
                        // calling it is a callvirt to no IL.
                        // (Debug.Assert only takes a bool already made.)
                        if ((callee.Key.StartsWith(ContractType, StringComparison.Ordinal) || callee.Key.StartsWith("Prove::", StringComparison.Ordinal))
                                && !callee.Key.Contains("::ForAll(") && !callee.Key.Contains("::Exists(")
                            || callee.Key.StartsWith("System.Diagnostics.Debug::Assert(", StringComparison.Ordinal)
                            || code == ILOpCode.Newobj && IsDelegateCtor(callee.Key, strict: true)
                            || ModelledArgumentGuard(callee) || ModelledStringMember(callee) || TimeExpression(callee, code) || ReadsFunctionalValue(callee))
                            continue;
                        // A complete summary admits only local constructors
                        // that copy arguments into a new object. Its links
                        // stay accounted for even if the object is returned.
                        if (code == ILOpCode.Newobj && (publishing != null || FieldWrites(method, depth) != null))
                            continue;
                        only = callee.Def is not null &&
                            (ReachesOnlyArguments(callee.Def, depth + 1) || TrackedStore(at))
                            && Touches(DeclaringType(callee.Def));
                        continue;
                    }
                    case ILOpCode.Switch:
                    {
                        IlDecoder.SkipSwitch(ref il);
                        continue;
                    }
                }
                il.Offset += OperandSize(code);
            }
        }
        return only;
    }

    // A type whose fields (its bases' too) are all numbers: an object of
    // it leads to no other.
    bool NumbersOnly(string type)
        => LayoutOf(type).Fields.All(f => f.Slot.Kind == 'z' || f.Slot.Kind == 's' && (f.Slot.Type is null || world.Enums.ContainsKey(f.Slot.Type) || !HoldsObjects(f.Slot.Type)));

    // A type's static constructor, or null for none. Unknown types are unsupported.
    MethodRef? CctorOf(string type)
    {
        if (!world.Types.TryGetValue(type, out var d) || d is not var (m, h))
            throw new Unsupported("the static constructor of a type not read: " + type);
        return CctorOf(m, h);
    }

    MethodRef? CctorOf(Module m, TypeDefinitionHandle h)
    {
        foreach (var mh in m.R.GetTypeDefinition(h).GetMethods())
            if (m.R.GetString(m.R.GetMethodDefinition(mh).Name) == ".cctor")
                return world.Resolve(m, mh).Def;
        return null;
    }

    static string? FieldTypeOf(Module m, int token)
    {
        var h = MetadataTokens.EntityHandle(token);
        return h.Kind == HandleKind.FieldDefinition ? m.R.GetFieldDefinition((FieldDefinitionHandle)h).DecodeSignature(new TypeText(m), null)
             : h.Kind == HandleKind.MemberReference ? m.R.GetMemberReference((MemberReferenceHandle)h).DecodeFieldSignature(new TypeText(m), null)
             : null;
    }

    // A value for Contract.Result<T>(), or null for a method that returns
    // nothing or something Result can't stand for.
    int _results;
    Val? FreshResult(string type, Val[]? passed = null, Slot? declaredResult = null)
    {
        if (type == "String[]")
        {
            string name = $"result{_results++}";
            return UnknownStringArray(name, _s.FreshBool(name + "_null"));
        }
        // A result can wrap an array or object made by the caller, directly
        // or inside another argument. Even an empty write frame permits
        // allocating a wrapper. Its fields need not have pre-entry ids.
        void AllowReturnedReferences()
        {
            if (passed is not null && _regions.Any(r => !r.PreExisting
                && (r.ArrayOf is not null || passed.Length > 0 && r.IsObject)))
                _escapedAll = true;
        }
        if (ReferenceTuple(type) && (_execution?.Method.M ?? _code).IsFSharp)
        {
            var tuple = new Slot(0, 0, false, 'P') { Type = type };
            return FunctionalInput(tuple, $"out{_results++}", false, false, report: false, passed: passed);
        }
        if (type != "Void" && TrySlotOf(type) is { Kind: 'r', Type: not null } obj && !type.EndsWith('&') && obj.Type != "array")
        {
            // An object: any the caller can know of, or one it can't (one
            // not seen yet stands for it). Of those the caller made, the
            // ones passed in; one passed in may lead to any it made.
            AllowReturnedReferences();
            var made = (passed ?? []).SelectMany(ObjectRegions).Where(k => _regions[k].IsObject && !_regions[k].PreExisting).ToList();
            if (made.Count > 0)
                made.AddRange(Enumerable.Range(0, _regions.Count).Where(k => _regions[k].IsObject && !_regions[k].PreExisting));
            Val id = _s.Fresh($"result{_results++}", 32);
            if (declaredResult?.Nullness == 1) id = _s.Ite(_s.NonZero(id), id, OneIndex);
            return ObjectFrom(id, type, id.Smt, made);
        }
        if (type != "Void" && TrySlotOf(type) is { Kind: 'p' or 'V' } functional)
            return FunctionalInput(declaredResult ?? functional, $"out{_results++}", false, false, report: false, passed: passed);
        // The callee is checked with default comparers only.
        if (type != "Void" && IsImmutableTable(type) && LoopImmutable(SlotOf(type), $"out{_results++}") is { } made0) return Declared(made0);
        if (type != "Void" && IsImmutableSequence(type)) return Declared(AnySequence(type, $"listResult{_results}", _s.FreshBool($"listResult{_results++}_null"), false, input: false));
        Val Declared(Val value) => declaredResult?.Nullness == 1 ? value with { Null = null } : value;
        if (type != "Void" && TrySlotOf(type) is { Kind: 'l' } list)
            return SymbolicList(list, $"listResult{_results++}", input: false, required: false);
        // A string: any (a new one too: its id is any but null's, unless null).
        if (type != "Void" && TrySlotOf(type) is { Kind: 't' })
            return StringOf(_s.Fresh($"result{_results++}", 32));
        if (type == "Void" || TrySlotOf(type) is not { Kind: 's' } slot)
            return null;
        // A struct that holds objects (a union): its objects are read from
        // the bits as one of those escaped, so the ones passed in (and any
        // made that they may lead to) are among them.
        if (slot.Type is not null && HoldsObjects(slot.Type))
        {
            AllowReturnedReferences();
            bool Reference(int k) => _regions[k].IsObject || _regions[k].ArrayOf is not null;
            var given = (passed ?? []).SelectMany(ObjectRegions).Where(Reference).ToList();
            _escaped.UnionWith(given);
            if (given.Any(k => !_regions[k].PreExisting))
                _escaped.UnionWith(Enumerable.Range(0, _regions.Count).Where(k => Reference(k) && !_regions[k].PreExisting));
        }
        Val v = FreshScalar($"result{_results++}", slot);
        if (Primitive(type) == "Boolean")
            _s.Defs.Append($"(assert (bvule {v.Smt} (_ bv1 8)))\n"); // 0 or 1, as bool inputs
        return _s.Resize(v, slot.StackWidth, slot.Signed);
    }

    // The methods whose contracts a proof took on trust (it called them).
    public readonly HashSet<MethodRef> Relies = new();

    // The text of a string literal the IL pushed (a contract's expression
    // or message), or null.
    readonly Dictionary<int, string> _texts = new();
    string? TextOf(Val v) => v.Span is { } sp && _texts.TryGetValue(sp.Mem, out string? t) ? t : null;

    public bool HasSymbolicAssumption { get; private set; }
    int _collectorChecksLeft = -1;
    int _queueChecksLeft = 16;
    public bool PruneCalls { get; private init; }
    public Proof RetryWithPruning() => Restart(true, _testedWriters);
    Proof Restart(bool prune, string[] writers)
    {
        var next = new Proof(world, nativeWidth)
        {
            AliasCase = AliasCase, RecursivePeers = RecursivePeers, PruneCalls = prune, _skipQueueOrder = _skipQueueOrder,
            Intrinsics = Intrinsics, _testedWriters = writers, ShortInputRun = ShortInputRun, QueueReplay = QueueReplay,
            _replayOpaqueHistory = _replayOpaqueHistory, _safetyOnly = _safetyOnly,
            ReachWitness = _safetyOnly ? ReachWitness : null
        };
        foreach (var c in _shared.Values) next._shared[c.Type] = new(c.Type, c.Layout, c.Stride);
        next._wrongFacts.UnionWith(_wrongFacts);
        return next;
    }
    public bool DeferredOpaquePath { get; private set; }

    // An Assume: taken as true. In a callee's contract block run at a call
    // site it is the caller's to show, as a Requires is: nothing runs it
    // there (Prove.Assume does nothing at run time), so the caller's path
    // mustn't narrow on it unasked.
    void AssumeIn(State st, Cond c, Frame f, string text)
    {
        if (_compareMutation) throw new Unsupported("an Assume can restrict the mutation comparison");
        if (_strengtheningTrial)
            throw new Unsupported("an Assume can restrict a stronger contract trial");
        if (_interfaceEntries.Count != 0 && f.Pass is not { After: true } and not { CallSite: not null })
            Oblige(st, _s.Or(_s.Not(_interfaceDomain), c), "an Assume restricts interface inputs", f.Method, st.Pc);
        if (_machine != null) throw new Unsupported("[StateMachine] cannot restrict histories with Assume");
        if (_concurrent != null && !(f.Root && f.Method == _self && st.Pc < f.PreconditionsEnd && st.Stack.Count == 0))
            throw new Unsupported("[ConcurrentProve] cannot restrict schedules with Assume");
        if (_indices.Count > 0 || _mapping != 0)
            throw new Unsupported("an assumption inside a quantified predicate");
        if (_inference != null && f.Pass is not { After: true } && (!f.Root || st.Pc >= f.PreconditionsEnd || st.Stack.Count != 0))
            _inference = null; // A body assumption must not hide an input.
        // Only the annotated method's entry assumptions define the comparison domain.
        if ((_equivalentTo != null || _deterministic || _rules != null) && !_secondCall
            && !(f.Root && st.Pc < f.PreconditionsEnd && st.Stack.Count == 0)
            && f.Pass is not { After: true } and not { CallSite: not null })
            Oblige(st, c, "an Assume restricts the inputs to " + (_rules != null ? "[DecisionTable]" : _deterministic ? "[Deterministic]" : "[EquivalentTo]"), f.Method, st.Pc);
        if (st.Path.K != false && c.K != true && _constructing > 0)
            _quietDoubts++;  // a replay may not narrow on what no one checked
        else if (f.Pass?.CallSite is string site && st.Path.K != false && c.K != true && _quiet == 0)
            _obligations.Add(new(st.Path, c, $"breaks the Assume of {Short(f.Method.Key)}" + (text.Length > 0 ? ": " + text : ""), site, f.Pass.Caller, f.Pass.CallSitePc));
        else
            TrustAssume(st, c, f, text);
        // The compiler can keep a previous statement's result on the
        // stack across Assume. Its allocation already happened in the body.
        // An async display class may stay on the stack across the first
        // assumption. Its creation is part of the compiler's entry setup.
        if (st.Pc < f.PreconditionsEnd && st.Stack.Count != 0
            && !(f.Method == CoverageMethod && st.Stack.All(v => v.Clo != null)))
            Admit(f, st.Path);
        else
            EntryCondition(f, st, c);
        HasSymbolicAssumption |= c.K == null;
        st.Path = _s.And(st.Path, c);
    }

    // The old way of writing a Requires: `if (bad) throw ...;` before
    // Contract.EndContractBlock. In the method's own proof the throw's path
    // is one its Requires rules out; at a call site it is the caller's
    // failure, reported as any throw.
    // Only in a method that states a contract: a block that only Decreases
    // ends (a method keeping its type's invariant) has no if-throw Requires.
    bool OldStyleRequires(Frame f, int pc) => f.Pass is { CallSite: null, After: false, CheckInlineRequires: false } && pc < Contracts(f.Method).BlockEnd && Stated(f.Method)
        // A guard copied with its EndContractBlock is a check on this method.
        && !(f.Method.M.IsFSharp && GuardEnd(f.Method, pc) is (_, ClauseOrigin.Inlined));
    readonly Dictionary<MethodRef, bool> _stated = new();
    bool Stated(MethodRef method) => _stated.TryGetValue(method, out bool known) ? known : _stated[method] = StatedContract(method).Has;

    // "Type::field" -> "Type".
    static string FieldOwner(string field) => field[..field.LastIndexOf("::", StringComparison.Ordinal)];

    // Contract.ForAll(lo, hi, i => p(i)): the lambda's body is run once, on a
    // fresh index q, giving p(q) as definitions that mention q. Those (and
    // only those) are written again as functions of q, so the result is a
    // real quantifier, (forall ((q (_ BitVec 32))) (=> (lo <= q < hi) p(q))).
    // Checked (an Ensures, a Requires at a call site), Z3 looks for one q
    // that fails; assumed, Z3 instantiates it where it needs. A check inside
    // the body (an index out of range) is an obligation on q itself: for
    // every q in range. Check decides it without the quantifier first (a
    // Boolean held by its instances), then with it.
    int _forAlls;
    readonly Stack<string> _indices = new();
    // The outermost one's: the path at its call, and where its body's
    // definitions start (what a string comparison in a body may be said on).
    Cond _forAllOuterPath = Cond.True;
    int _forAllCursor, _forAllRegions;
    readonly HashSet<string> _forAllNames = [];
    // Contract.Result<T>() inside a lambda: the result of the method whose
    // contract the ForAll is in.
    readonly Stack<Val?> _lambdaResult = new();
    Cond ForAll(Val lo, Val hi, Val del, State st, Frame outer, bool exists = false)
    {
        if (del.Del is not { } d)
            throw new Unsupported("Contract.ForAll of a delegate not made here");
        // Its body runs once for every index: one that writes memory would
        // write it for all of them, which a single run can't stand for.
        RequireReadOnlyPredicate(d.Fn, "a Contract.ForAll whose lambda writes memory", rangePredicate: true);
        if (!exists && lo.K == 0 && _indices.Count == 0 && d.Target?.Clo != null)
            _prefixPredicates.Add((hi, d));
        return Quantify(lo, hi, st, outer, exists, false, (i, range) => Predicate(d, i, range, st, outer));
    }

    static Val[] DelegateArgs(DelegateV d, params Val[] values) => d.Target?.Clo?.Bound is { } bound
        ? [bound.Receiver, bound.First, .. values]
        : d.Target is { } t
        ? [t.Clo is not null ? t : t.Ref is { } at ? new Val("this", 0, null, Ref: at) : t, .. values] : values;

    Cond Predicate(DelegateV d, Val value, Cond range, State st, Frame outer, int? callSite = null)
    {
        Val[] args = DelegateArgs(d, value);
        var entry = outer.Pass is { After: true } ? outer.Pass.Entry : outer.LambdaEntry;
        return PredicateResult(Run(d.Fn, args, [], range, st.Mem, lambdaEntry: entry, checks: outer.ChecksAt(st.Pc),
            trackPoints: callSite is int pc && outer.TracksAt(pc)));
    }

    Cond PredicateResult(List<Return> returns)
    {
        Cond body = Cond.False;
        foreach (var ret in returns)
            if (ret.Value is { } v)
                body = _s.Or(body, _s.And(ret.Path, _s.NonZero(v)));
        return body;
    }

    Cond Quantify(Val lo, Val hi, State st, Frame outer, bool exists, bool shortCircuit, Func<Val, Cond, Cond> predicate,
        List<ArrayUse>? reads = null, bool filter = false, bool firstMatch = false, bool inclusive = false,
        bool allWords = false, Action<string, Func<string, string>>? lift = null, bool exactText = false)
    {
        string q = $"fa{_forAlls++}";
        _s.Defs.Append($"(declare-const {q} (_ BitVec 32))\n");
        Val qv = new(q, 32, null);
        int start = _s.Defs.Length;
        if (allWords) _openRanges.Add(q);
        Cond range = allWords ? Cond.True : _s.And(_s.Compare("bvsle", lo, qv), _s.Compare(inclusive ? "bvsle" : "bvslt", qv, hi));
        // Run on the range alone: p(q) mustn't hold the path that led here,
        // or the quantifier's value would be wrong where it is used on
        // another one (Result() == ForAll(...)). What the body checks (an
        // index in range) is checked on that path, though.
        int checksBefore = _obligations.Count;
        _lambdaResult.Push(outer.Pass?.Result ?? (_lambdaResult.Count > 0 ? _lambdaResult.Peek() : null));
        if (_indices.Count == 0)
        {
            (_forAllOuterPath, _forAllCursor, _forAllRegions) = (st.Path, start, _regions.Count);
            _forAllNames.Clear();
            _forAllNames.Add(q);
        }
        _indices.Push(q);
        var enclosingCasts = _predicateCasts;
        List<Cond> casts = _predicateCasts = [];
        bool joins = _s.JoinStrings;
        _s.JoinStrings = false;
        bool relates = _s.StateDivisionFacts;
        _s.StateDivisionFacts = false;
        // Predicate paths start at the index range alone. Defer coverage until
        // we know the caller path and which earlier items stop this scan.
        var callerPoints = _pointPaths;
        _pointPaths = null;
        Dictionary<string, HashSet<int>>? predicatePoints;
        Cond body;
        try { body = predicate(qv, range); }
        finally
        {
            predicatePoints = _pointPaths;
            _pointPaths = callerPoints;
            _predicateCasts = enclosingCasts;
            _lambdaResult.Pop();
            _indices.Pop();
            _s.JoinStrings = joins;
            _s.StateDivisionFacts = relates;
        }
        // Each q's own: true outside the range (forall), false (exists).
        Cond each = exists ? _s.And(range, body) : _s.Or(_s.Not(range), body);
        // A numeric guard cuts the throwing path out of the predicate's
        // result. Keep it distinct from a normal false return. The check's
        // path includes the range, any filter and branches inside the body.
        Cond completion = Cond.True;
        int bodyChecks = _obligations.Count;
        if (shortCircuit || filter)
            for (int k = checksBefore; k < bodyChecks; k++)
            {
                var check = _obligations[k];
                if (check.StopsScan == q)
                    completion = _s.And(completion, _s.Or(_s.Not(check.Path), check.Prop));
            }
        // A symbolic prefix can make even two floating-point conversions
        // time out. Expand only a complete, statically known range. Keep
        // nested quantifiers and loop storage tracking on the general path.
        bool canThrow = completion.K != true;
        bool expand = shortCircuit && !inclusive && !firstMatch && (canThrow || casts.Count > 0) && lo.K == 0 && hi.K is <= ExactItems
            && _indices.Count == 0 && !_s.Nested && reads is null;
        string defs = _s.Defs.ToString(start, _s.Defs.Length - start);
        var atIndex = OverIndex(defs, q, hasWitness: !expand, out string extra);
        _s.Defs.Append(extra);
        lift?.Invoke(q, atIndex);
        if (expand)
            return ExactScan(st, exists, (int)hi.K!.Value, q, atIndex, each, completion, checksBefore, casts, predicatePoints);
        _s.Defs.Append($"(define-fun each_{q} (({q} (_ BitVec 32))) Bool {atIndex(each.Smt)})\n");
        // All stops on the first false, Any on the first true. Check a
        // potentially throwing predicate at q only if the scan reaches q.
        // each already supplies the neutral value outside the range.
        Cond reached = st.Path;
        bool needsPrefix = canThrow || shortCircuit && (checksBefore < bodyChecks || reads?.Count > 0 || casts.Count > 0);
        string earlier = "", prior = "true";
        if (needsPrefix || shortCircuit && predicatePoints != null)
        {
            earlier = $"(each_{q} p_{q})";
            if (exists) earlier = $"(not {earlier})";
            if (canThrow)
            {
                _s.Defs.Append($"(define-fun done_{q} (({q} (_ BitVec 32))) Bool {atIndex(completion.Smt)})\n");
                // An eager filter continues after either Boolean result.
                earlier = filter ? $"(done_{q} p_{q})" : $"(and (done_{q} p_{q}) {earlier})";
            }
            prior = $"(forall ((p_{q} (_ BitVec 32))) (=> (bvslt p_{q} {q}) {earlier}))";
        }
        if (predicatePoints != null)
            PublishPredicatePoints(predicatePoints, reached, prior);
        if (needsPrefix)
        {
            if (casts.Count > 0)
                CheckScanCasts(casts, reached, q, allWords ? Smt.Const(0x80000000, 32) : lo, earlier, prior);
            // Concrete retries can scan several fields of a record even
            // when the method takes no individual string arguments.
            bool sampleRange = (_compareMutation || _mutationTrial && _mutation is { Scope: null } &&
                (Retry != null || _stringInputs.Count > 1))
                && inclusive && lo.K == 0 && !filter && !allWords && _indices.Count == 0;
            if (sampleRange) _shortScans.Add(q, canThrow);
            Cond ScanCondition(string kind, string expression)
            {
                if (!sampleRange) return _s.Name(expression);
                // Keep quantifiers out of model values in witness trials.
                // Otherwise Z3 can print a quantified expression for the
                // casing input length instead of a concrete number.
                string name = $"{kind}_{q}";
                string declaration = $"(declare-const {name} Bool)\n";
                bool separate = _compareMutation || _plainTextLimit != null;
                string fact = separate ? $"(assert (= {name} {expression}))\n"
                    : $"(define-fun {name} () Bool {expression})\n";
                if (separate) _s.Defs.Append(declaration);
                _scanConditions.Add((_s.Defs.Length, fact, separate ? "" : declaration));
                _s.Defs.Append(fact);
                return new(name, null);
            }
            reached = _s.And(reached, ScanCondition("prior", prior));
            // Each read may be reached at a different index. Its path
            // already includes the range and branches inside the predicate.
            if (reads is not null)
                foreach (var read in reads)
                {
                    Cond used = _s.Name($"(exists (({q} (_ BitVec 32))) (and {atIndex(read.Path.Smt)} {prior}))");
                    UseArray(st, read.Region, read.Method, read.Pc, used);
                }
            // Check the throwing element on the original entry path. Only
            // the caller needs every reached callback to have completed.
            if (canThrow)
                st.Path = _s.And(st.Path, ScanCondition("complete", $"(forall (({q} (_ BitVec 32))) (=> {prior} (done_{q} {q})))"));
        }
        else
        {
            foreach (var outside in casts)
                CheckCastRange(_s.And(reached, outside));
        }
        for (int k = checksBefore; k < bodyChecks; k++)
            _obligations[k] = _obligations[k] with { Path = _s.And(reached, _obligations[k].Path) };
        if (filter && lift != null && !exists && body.K == true) return Cond.True;
        if ((_frequencyTrial || _rollingTrial || _removalTrial) && !allWords && !inclusive && lo.K is 0 or 1 && _indices.Count == 0 &&
            ShortRangePredicate(hi, q, exists) is { } exact) return exact;
        string real = $"({(exists ? "exists" : "forall")} (({q} (_ BitVec 32))) (each_{q} {q}))";
        // Hint generation uses the predecessor of the exclusive end.
        // Only the hints need that encoding, never the range test itself.
        if (inclusive) hi = _s.Binary("bvadd", hi, OneIndex);
        // Inside another one's body it depends on that one's index (each_q
        // mentions it): written as it is, so the outer one's rewriting
        // carries it, and the proof is asked with real quantifiers only.
        if (_indices.Count > 0)
        {
            _s.Nested = true;
            Cond inner = _s.Name(real);
            if (_indices.Count == 1)
            {
                string row = _indices.Peek();
                _pairPredicates.Add(new(row, q, $"{inner.Smt}_{row}", exists));
            }
            // Its witness and instances still hold, whatever the outer index.
            _s.Quantifiers.Add((inner.Smt, q, lo.Smt, hi.Smt, exists, real));
            return inner;
        }
        // Aggregate induction builds queries directly from the definitions.
        // Preserve the full text guard there, including during history replay.
        if (exactText) return _s.Name(real);
        return RegisterQuantifier(q, lo, hi, exists, real);
    }

    Cond RegisterQuantifier(string q, Val lo, Val hi, bool exists, string real)
    {
        // A Boolean of its own here (B_q); Check asks with the real
        // quantifier only what this can't settle.
        _s.Defs.Append($"(declare-const B_{q} Bool)\n");
        var result = new Cond($"B_{q}", null);
        // Its witness: where it fails (forall) or holds (exists), if it does.
        // Valid (it only says what the fresh w_q is), and with the
        // instances below (Smt.QuantifierHints) it gives Z3 the indices to
        // try.
        _s.Quantifiers.Add((result.Smt, q, lo.Smt, hi.Smt, exists, real));
        return result;
    }

    Cond ExactScan(State st, bool exists, int length, string q, Func<string, string> atIndex,
        Cond each, Cond completion, int checksBefore, List<Cond> casts,
        Dictionary<string, HashSet<int>>? predicatePoints)
    {
        // Instantiate the same indexed body as the quantified scan, including
        // separate NaN choices and the path to each check within the callback.
        Cond At(string expr, int i) => _s.Name($"(let (({q} (_ bv{i} 32))) {expr})");
        string holds = atIndex(each.Smt), done = atIndex(completion.Smt);
        var skipped = new Cond[length];
        Cond more = Cond.True, normal = Cond.True;
        for (int i = 0; i < length; i++)
        {
            skipped[i] = _s.Not(more);
            Cond completed = At(done, i), match = At(holds, i);
            normal = _s.And(normal, _s.Or(skipped[i], completed));
            more = _s.And(more, _s.And(completed, exists ? _s.Not(match) : match));
        }

        if (predicatePoints != null && length > 0)
        {
            var visited = skipped.Select((skip, i) => $"(and (= {q} (_ bv{i} 32)) (not {skip.Smt}))");
            PublishPredicatePoints(predicatePoints, st.Path, $"(or {string.Join(" ", visited)})");
        }

        Cond SafeOnVisitedIndices(string condition)
        {
            string required = atIndex(condition);
            Cond safe = Cond.True;
            for (int i = 0; i < length; i++)
                safe = _s.And(safe, _s.Or(skipped[i], At(required, i)));
            return safe;
        }

        foreach (var outside in casts)
            CheckCastRange(_s.And(st.Path, _s.Not(SafeOnVisitedIndices($"(not {outside.Smt})"))));
        // Keep one obligation per source check. A failure at any visited
        // index must still be visible on the original entry path.
        for (int k = checksBefore; k < _obligations.Count; k++)
        {
            var check = _obligations[k];
            Cond safe = SafeOnVisitedIndices($"(=> {check.Path.Smt} {check.Prop.Smt})");
            _obligations[k] = check with { Path = st.Path, Prop = safe };
        }
        // On a normal exit, reaching the end means All held or Any missed.
        st.Path = _s.And(st.Path, normal);
        return exists ? _s.Not(more) : more;
    }

    // The definitions in defs that mention q (or one that does) written
    // again with q as their first parameter (name_q, q the quantifier's own
    // variable, so a nested one's don't clash). Return the same rewrite
    // for the predicate and any paths that read array storage.
    static readonly System.Text.RegularExpressions.Regex SmtToken = new(@"[A-Za-z_][A-Za-z0-9_.!$]*");
    readonly HashSet<string> _predicateIndices = new();
    Func<string, string> OverIndex(string defs, string q, bool hasWitness, out string extra)
    {
        var deps = new Dictionary<string, bool>();  // name -> takes parameters
        var sb = new StringBuilder();
        string Rewrite(string text) => SmtToken.Replace(text, mt =>
        {
            if (!deps.TryGetValue(mt.Value, out bool withParams))
                return mt.Value;
            bool applied = mt.Index > 0 && text[mt.Index - 1] == '(';
            return withParams || applied ? $"{mt.Value}_{q} {q}" : $"({mt.Value}_{q} {q})";
        });
        bool Mentions(string text) => SmtToken.Matches(text).Any(mt => mt.Value == q || deps.ContainsKey(mt.Value));
        foreach (string line in defs.Split('\n', StringSplitOptions.RemoveEmptyEntries))
        {
            if (!line.StartsWith("(define-fun ", StringComparison.Ordinal))
            {
                // A NaN choice is already a function of all enclosing indices.
                // Rewrite its applications just like any other use of q.
                // A prefix frequency is a single function of the boundary
                // and key for a fixed array snapshot. Lift both arguments.
                if (line.StartsWith("(declare-fun occurrences_", StringComparison.Ordinal)
                    || line.StartsWith("(declare-fun char_at_", StringComparison.Ordinal)
                    || line.StartsWith("(declare-fun nan", StringComparison.Ordinal)
                    || line.StartsWith("(declare-fun map_delta", StringComparison.Ordinal))
                    continue;
                // A value made in the body (a contracted call's result, its
                // memory after) is one per index, not one for all. A nested
                // quantifier index or an arbitrary slot used only to check
                // an array obligation never supplies a predicate result.
                // Facts of strings (a bound, a literal's text, what equal
                // texts share) are true of any index: kept, unless they
                // depend on it.
                bool stringFact = line.StartsWith("(declare-fun str_", StringComparison.Ordinal) || line.StartsWith("(declare-fun cls_", StringComparison.Ordinal)
                    || System.Text.RegularExpressions.Regex.IsMatch(line, @"^\(declare-const (strlit|text_diff|B_slice)\d+ ")
                    || line.StartsWith("(assert ", StringComparison.Ordinal) && System.Text.RegularExpressions.Regex.IsMatch(line, @"\b(str_len|str_byte|str_cls|text_diff\d+)\b");
                if (stringFact && Mentions(line))
                    throw new Unsupported("a Contract.ForAll whose lambda reads or compares strings at its index");
                if (!stringFact && !System.Text.RegularExpressions.Regex.IsMatch(line, @"^\(declare-const (?:fa|rowIndex)\d+ \(_ BitVec 32\)\)$"))
                    throw new Unsupported("a Contract.ForAll whose body makes a value of its own (" + line[..Math.Min(40, line.Length)] + "): a call with a contract in its lambda?");
                continue;
            }
            // (define-fun NAME (PARAMS) SORT BODY)
            int nameEnd = line.IndexOf(' ', 12);
            string name = line[12..nameEnd];
            if (!Mentions(line[nameEnd..]))
                continue;
            int p0 = nameEnd + 1, depth = 0, p1 = p0;
            for (; p1 < line.Length; p1++)
            {
                if (line[p1] == '(') depth++;
                else if (line[p1] == ')' && --depth == 0) break;
            }
            string parms = line[(p0 + 1)..p1];  // inside the parentheses
            string rest = Rewrite(line[(p1 + 1)..]);
            sb.Append($"(define-fun {name}_{q} (({q} (_ BitVec 32)){(parms.Length > 0 ? " " + parms : "")})");
            if (_s.BoundWideProducts) _s.LiftProduct(rest, _s.Defs.Length + sb.Length);
            sb.Append(rest).Append('\n');
            deps[name] = parms.Length > 0;
            if (name.StartsWith("search_fact_", StringComparison.Ordinal) || name.StartsWith("split_fact_", StringComparison.Ordinal))
                sb.Append($"(assert (forall (({q} (_ BitVec 32))) ({name}_{q} {q})))\n");
            // At a witness w for a predicate reading a[i-1] and a[i], the
            // frame and value bounds also matter at w-1. Instantiate them
            // at the actual index expressions, using the functions above.
            if (hasWitness && parms.Length == 0 && _predicateIndices.Contains(name))
                _s.WitnessIndices.Add((q, $"({name}_{q} w_{q})", name));
        }
        extra = sb.ToString();
        return Rewrite;
    }

    // Termination of recursion (Prove.Decreases(m) in the contract block): the
    // proof of a method takes m on entry; where it calls itself, the
    // callee's m must be smaller, and never below 0. Its proof assumes its
    // Ensures for the recursive call, which is induction on m: sound only if
    // m goes down. A method calling itself without one is reported.
    // The entry measure is per entry state (states the engine keeps apart,
    // one per concrete type of an input, each run Decreases): an ite over
    // their paths, and _measuredWhen is where one was given.
    Val? _measure;
    Cond _measuredWhen = Cond.False;
    void Decreases(Val m, State st, Frame f, int pc)
    {
        // Outside a contract block (a method run inline) it says nothing: a
        // call to itself is then reported as having no measure.
        if (f.Pass is not { } pass || pc >= Contracts(f.Method).BlockEnd)
            return;
        if (pass.After || !Recursive(f.Method))
            return;
        Measure(m, st.Path, pass, f.Method, "Prove.Decreases measure");
    }

    void Measure(Val m, Cond path, Pass pass, MethodRef method, string kind)
    {
        pass.MeasuredWhen = _s.Or(pass.MeasuredWhen, path);
        if (pass.CallSite is null)
        {
            _measure = _measure is null ? m : _s.Ite(path, m, _measure);
            _measuredWhen = _s.Or(_measuredWhen, path);
            return;
        }
        if (_measure is null || _quiet != 0 || path.K == false)
            return;
        Cond down = _s.And(_s.Compare("bvsge", m, Smt.Const(0, 64)), _s.Compare("bvslt", m, _measure));
        if (down.K == true) return;
        _obligations.Add(new(path, down, $"{StepName(method)} with a {kind} that doesn't go down to a value >= 0",
            pass.CallSite, pass.Caller, pass.CallSitePc));
    }

    void Require(State st, Cond c, Frame f, string text, int pc)
    {
        // The helper's caller, this method, must establish a copied one.
        if (Copied(f.Method, pc) && f.Pass is not { After: true } and not { CallSite: not null })
        {
            Oblige(st, c, "breaks a Requires inlined from a helper" + (text.Length > 0 ? ": " + text : ""), f.Method, pc);
            st.Path = _s.And(st.Path, c);
            return;
        }
        Pass pass = f.Pass ?? throw new Unsupported("Contract.Requires in " + Short(f.Method.Key) + " outside its contract block");
        if (pass.After) return; // met before the body

        // At a call, the caller must establish the precondition. The method's
        // own proof and subsequent preconditions can then rely on it.
        if (pass.CallSite is not null && st.Path.K != false && c.K != true)
        {
            if (_constructing > 0)
                _quietDoubts++;  // a replay: what the caller passes isn't checked
            else if (_quiet == 0)  // not inside a callee's own Ensures, whose proof asks it
                _obligations.Add(new(st.Path, c, $"breaks the Requires of {pass.Interface ?? Short(f.Method.Key)}" + (text.Length > 0 ? ": " + text : ""),
                    pass.CallSite, pass.Caller, pass.CallSitePc, Requirement: world.Editor == null ? null : new(f.Method, pc)));
        }
        if (pass.CallSite == null)
        {
            if (f.Root)
                foreach (var (rule, _, domain) in _interfaceEntries)
                    Oblige(st, _s.Or(_s.Not(domain), c), $"requires more than {Short(rule.Slot.Key)}", f.Method, pc);
            if (pass.CheckInlineRequires)
                Oblige(st, c, $"breaks the Requires of {Short(f.Method.Key)}",
                    pass.CallSiteMethod ?? f.Method, pass.CallSiteMethod == null ? pc : pass.CallSitePc);
            if (f.Method == _equivalentTo)
                Oblige(st, c, $"breaks the Requires of {Short(f.Method.Key)} in [EquivalentTo]", f.Method, pc);
            EntryCondition(f, st, c);
            TrustRequires(st, c, f, text, pc);
        }
        st.Path = _s.And(st.Path, c);
        if (pass.CallSite is null && st.Trace != null) Record(st, new(pc, "Requires"));
    }

    bool ContractMember(string name, int count, string[] methodArgs, State st, Frame f, int pc)
    {
        if (name is not ("ForAll" or "Exists"))
            _replayContracts.Add(f.Method);
        var stack = st.Stack;
        Val Pop() { Val v = stack[^1]; stack.RemoveAt(stack.Count - 1); return v; }
        switch (name)
        {
            case "Requires" or "Assert" or "Assume":
            {
                // (condition, message, expression, member, file, line) here,
                // filled in by the compiler; (condition[, message]) on .NET.
                var a = new Val[count];
                for (int i = count - 1; i >= 0; i--) a[i] = Pop();
                string? message = count > 1 ? TextOf(a[1]) : null, expression = count > 2 ? TextOf(a[2]) : null;
                Cond c = _s.NonZero(a[0]);
                string text = string.Join(": ", new[] { expression, message }.Where(x => x is not null));
                if (name == "Assert")
                {
                    Assertion(f, st);
                    Oblige(st, c, "fails a Contract.Assert" + (text.Length > 0 ? ": " + text : ""), f.Method, pc);
                }
                else if (name == "Assume")
                    AssumeIn(st, c, f, text);
                else
                    Require(st, c, f, text, pc);
                return true;
            }
            case "Ensures":
            {
                string? message = count > 1 ? TextOf(Pop()) : null;
                Cond c = _s.NonZero(Pop());
                // The copied helper body shows what it returns.
                if (Copied(f.Method, pc)) return true;
                if (_inference != null && f.Method == _self) _inference.HasEnsures = true;
                Pass pass = f.Pass ?? throw new Unsupported("Contract.Ensures in " + Short(f.Method.Key) + " outside its contract block");
                if (!pass.After)
                    return true;  // holds after the body
                if (pass.CallSite is not null)
                    st.Path = _s.And(st.Path, c);  // the caller may rely on it
                else if (st.Path.K != false && c.K != true)
                {
                    string what = pass.Interface is string slot ? $"breaks the Ensures of {slot}" : "breaks its Ensures";
                    _obligations.Add(new(st.Path, c, $"{what}{(message is null ? "" : ": " + message)} (IL_{pc:x4})",
                        pass.Where, f.Method, pc, Trace: st.Trace));
                }
                return true;
            }
            case "Result":
                // A predicate can refer to the return value without any
                // OldValue reads of its own, even in a separate clause.
                if (f.OldSites != null) _predicateSnapshots[f.Method] = f.OldSites;
                if (_checkingResult && f.Pass == null && _lambdaResult.Count > 0)
                    _resultSite ??= _firstEnsures;
                stack.Add(f.Pass?.Result ?? (f.Pass is null && _lambdaResult.Count > 0 ? _lambdaResult.Peek() : null)
                    ?? throw new Unsupported("Contract.Result of " + Short(f.Method.Key) + ", of a type it can't stand for"));
                return true;
            case "OldValue":
            {
                // In a predicate, the operand itself read the entry memory at q.
                if (f.OldSites?.Contains(pc) == true)
                    return true;
                Pass pass = f.Pass ?? throw new Unsupported("Contract.OldValue outside a contract block");
                if (!pass.After)
                {
                    OldValueMeasure(f, pc, methodArgs, stack[^1], st.Path, pass);
                    // A split reference can reach the same OldValue on
                    // several paths. Keep each value under its own path.
                    pass.Old[pc] = pass.Old.TryGetValue(pc, out Val? prior)
                        ? MergeVal(st.Path, stack[^1], prior) : stack[^1];
                }
                else if (pass.Old.TryGetValue(pc, out Val? old))
                {
                    stack.RemoveAt(stack.Count - 1);
                    stack.Add(old);
                }
                else
                    throw new Unsupported("Contract.OldValue on a path the first pass didn't take");
                return true;
            }
            case "EndContractBlock":
                return true;
            case "ForAll" when count == 3:
            {
                Val del = Pop(), hi = Pop(), lo = Pop();
                // .NET throws ArgumentException for a range given backwards.
                Oblige(st, _s.Compare("bvsle", lo, hi), "calls Contract.ForAll with fromInclusive > toExclusive, which throws", f.Method, pc);
                stack.Add(_s.FromCond(ForAll(lo, hi, del, st, f)));
                return true;
            }
            case "ForAll" or "Exists" when count == 2 && methodArgs is [var itemType]:
            {
                Val del = Pop(), source = Pop();
                stack.Add(_s.FromCond(ItemsForAll(st, f, pc, itemType, source, del, name == "Exists")));
                return true;
            }
            case "Exists" when count == 3:
            {
                // Exists(lo, hi, p) is not ForAll(lo, hi, not p).
                Val del = Pop(), hi = Pop(), lo = Pop();
                Oblige(st, _s.Compare("bvsle", lo, hi), "calls Contract.Exists with fromInclusive > toExclusive, which throws", f.Method, pc);
                stack.Add(_s.FromCond(ForAll(lo, hi, del, st, f, exists: true)));
                return true;
            }
            case "Invariant":
            {
                string? message = count > 1 ? TextOf(Pop()) : null;
                Cond c = _s.NonZero(Pop());
                string check = f.Pass?.Invariant ?? throw new Unsupported("Contract.Invariant outside a [ContractInvariantMethod] method");
                if (check.Length > 0 && _constructing > 0 && st.Path.K != false && c.K != true)
                    _quietDoubts++;
                else if (check.Length > 0 && _quiet == 0 && st.Path.K != false && c.K != true)
                {
                    // Generated record constructors and setters may have no
                    // sequence points. Keep the invariant clause as a source
                    // location when the responsible method has none.
                    var at = f.Pass.CallSiteMethod;
                    if (at != null && at.M.SourceAt(at.H, f.Pass.CallSitePc) == null &&
                        f.Method.M.SourceAt(f.Method.H, pc) != null)
                        at = null;
                    _obligations.Add(new(st.Path, c, $"{check} (IL_{pc:x4}{(message is null ? "" : ": " + message)})", f.Pass.Where,
                        at ?? f.Method, at is null ? pc : f.Pass.CallSitePc));
                }
                st.Path = _s.And(st.Path, c);
                return true;
            }
        }
        throw new Unsupported("Contract." + name);
    }

    // The arguments and locals a ldarga or ldloca names.
    static List<(bool IsArg, int Index, bool Ticks)> AddressTaken(BlobReader il, Frame? frame = null)
    {
        var found = new List<(bool, int, bool)>();
        il.Offset = 0;
        while (il.RemainingBytes > 0)
        {
            int op = il.ReadByte();
            if (op == 0xFE)
                op = 0xFE00 | il.ReadByte();
            var code = (ILOpCode)op;
            switch (code)
            {
                case ILOpCode.Ldarga_s or ILOpCode.Ldloca_s or ILOpCode.Ldarga or ILOpCode.Ldloca:
                {
                    bool arg = code is ILOpCode.Ldarga_s or ILOpCode.Ldarga;
                    int index = code is ILOpCode.Ldarga_s or ILOpCode.Ldloca_s ? il.ReadByte() : il.ReadUInt16();
                    string? type = frame == null ? null : (arg ? frame.ArgSlots : frame.LocalSlots)[index].Type;
                    found.Add((arg, index, TimeRules.IsTimeType(type) && ReadsTicks(frame!.Method.M, type, il)));
                    continue;
                }
                case ILOpCode.Switch:
                {
                    IlDecoder.SkipSwitch(ref il);
                    continue;
                }
            }
            il.Offset += OperandSize(code);
        }
        return found;
    }

    // The offsets branches and switches jump to.
    static HashSet<int> BranchTargets(BlobReader il) => IlDecoder.BranchTargets(il);

    static int OperandSize(ILOpCode code)
    {
        int bytes = InstructionStream.Operand((ushort)code);
        return bytes >= 0 ? bytes : throw new Unsupported("a variable-length switch operand");
    }

    // !!0 in a generic method's types, by its type arguments.
    internal static string Subst(string type, string[] typeArgs)
        => typeArgs.Length == 0 || !type.Contains("!!") ? type
            : System.Text.RegularExpressions.Regex.Replace(type, @"!!(\d+)", mm => typeArgs[int.Parse(mm.Groups[1].Value)]);

    // Which arrays' memory a state's refs and spans (but whole arrays,
    // which meet as one of either) are into: paths alike in this merge.
    int ArrayMemory(Val? v)
        => v?.Ref is { } at && at.Mem < _regions.Count && _regions[at.Mem].ArrayOf is not null ? at.Mem
         : v?.Span is { } sp && v.Obj is null && sp.Mem < _regions.Count && _regions[sp.Mem].ArrayOf is not null && Whole(v) is null ? sp.Mem
         : -1;

    // Two instances of the same generated type can capture different
    // values. Use instance identity, including for closures returned from
    // helpers. Memory regions are nonnegative and -1 means no location.
    readonly Dictionary<Closure, int> _closurePaths = new(ReferenceEqualityComparer.Instance);

    int MergeLocation(Val value)
    {
        // A mutable collection is a location. Keep different receivers
        // apart until the call consumes them, then MergeMem can join the
        // effects on each region without losing writes through aliases.
        if (value.Table is { Region: >= 0 } table)
            return table.Region;
        // A selector can read a struct field through either of two
        // records. Keep interior addresses in distinct regions apart
        // until the field values can be joined.
        if (_collectorChecksLeft >= 0 && value is { Smt: "ref", Ref: { } field })
            return field.Mem;
        if (value.Clo is not { } closure || world.Types.GetValueOrDefault(closure.Type)?.M.IsFSharp != true)
            return ArrayMemory(value);
        if (!_closurePaths.TryGetValue(closure, out int key))
            _closurePaths.Add(closure, key = -2 - _closurePaths.Count);
        return key;
    }

    ListPartitions? _listCases;

    string MergeKey(State st)
        => string.Join(",", st.Args.Concat(st.Locals).Concat(st.Stack).Select(MergeLocation))
            + (st.Zero == null ? "" : RegionKey(st.Zero)) + _listCases?.Key(st.Mem);

    State Merge(List<State> states)
    {
        if (states.Count == 1)
            return states[0];
        State r = states[0].Fork(states[0].Pc, states[0].Path);
        for (int i = 1; i < states.Count; i++)
        {
            State o = states[i];
            if (o.Stack.Count != r.Stack.Count)
                throw new Unsupported("stacks of different heights meet");
            Cond c = o.Path;
            for (int j = 0; j < r.Args.Length; j++) r.Args[j] = _s.Ite(c, o.Args[j], r.Args[j]);
            for (int j = 0; j < r.Locals.Length; j++) r.Locals[j] = _s.Ite(c, o.Locals[j], r.Locals[j]);
            for (int j = 0; j < r.Stack.Count; j++) r.Stack[j] = MergeVal(c, o.Stack[j], r.Stack[j]);
            if (r.Zero != null) r.Zero = MergeRegion(c, o.Zero!, r.Zero);
            r.Mem = MergeMem(c, o.Mem, r.Mem);
            if (r.FreshArrays != o.FreshArrays)
                MergeArrayUses(r, o);
            if (o.ResolvedIds != r.ResolvedIds) r.ResolvedIds = null;
            if (o.CctorStores != r.CctorStores)
                r.CctorStores = null;
            if (r.Trace != o.Trace)
                r.Trace = JoinPaths(c, o.Trace, r.Trace);
            r.Path = _s.Or(r.Path, o.Path);
        }
        return r;
    }

    ImmutableDictionary<int, string> MergeMem(Cond c, ImmutableDictionary<int, string> a, ImmutableDictionary<int, string> b)
    {
        // A region only one side has written still has its first contents on
        // the other: a literal's characters, a static field's zero. (A
        // callee's own local, gone with it, can take zero: nothing reads it.)
        var r = b;
        foreach (int region in a.Keys.Union(b.Keys))
        {
            if (_tableRegions.Contains(region))
            {
                // A region created on just one branch can only be read on that branch.
                if (a.TryGetValue(region, out var left))
                    r = r.SetItem(region, b.TryGetValue(region, out var right) ? JoinTables(c, left, right) : left);
                continue;
            }
            string fa = a.TryGetValue(region, out string? x) ? x : Initial(region);
            string fb = b.TryGetValue(region, out string? y) ? y : Initial(region);
            if (fa != fb && c.K is null)
            {
                string merged = _s.MemFn($"(ite {c.Smt} ({fa} a) ({fb} a))");
                if (_countedByte is not null)
                    _counts[(region, merged)] = _s.Ite(c, ByteCount(region, fa), ByteCount(region, fb));
                if (_regions[region].IsObject) _s.JoinWords(merged, c, fa, fb);
                MergeListFields(region, merged, c, fa, fb);
                JoinItems(merged, c, fa, fb);
                r = r.SetItem(region, merged);
            }
            else
                r = r.SetItem(region, c.K == false ? fb : fa);
        }
        return r;
    }

    // ------------------------------------------------------------ memory

    Val ScaledBytes(Val count, int stride)
    {
        if (count.K is ulong n)
        {
            long bytes = ByteRanges.KnownBytes(n, stride);
            if (bytes >= 0) return Smt.Const((ulong)bytes, 64);
        }
        return _s.Binary("bvmul", _s.Resize(count, 64, false), Smt.Const((ulong)stride, 64));
    }

    // Is [offset, offset + bytes) inside the region?
    Cond InBounds(RefV at, int bytes)
    {
        // A reference to a shared object and its field's offset stay inside.
        if (InSharedRegion(at.Mem)) return Cond.True;
        Val size = _regions[at.Mem].Size;
        if (at.Offset.K is ulong start && size.K is ulong length)
            return ByteRanges.InBounds(start, bytes, length) ? Cond.True : Cond.False;
        Val n = Smt.Const((ulong)bytes, 64);
        return _s.And(_s.Compare("bvule", n, size), _s.Compare("bvule", at.Offset, _s.Binary("bvsub", size, n)));
    }

    string MemoryVersion(ImmutableDictionary<int, string> mem, int region) =>
        mem.TryGetValue(region, out string? version) ? version : Initial(region);

    Val LoadMem(ImmutableDictionary<int, string> mem, RefV at, int bytes)
    {
        // An alias can change the contents without calling a method
        // on the owner. An invariant may still use the array's length.
        if (_inInvariant > 0 && _regions[at.Mem].ArrayOf is not null)
            throw new Unsupported("reading array contents in an object invariant");
        string fn = MemoryVersion(mem, at.Mem);
        var parts = Enumerable.Range(0, bytes).Reverse()
            .Select(i => $"({fn} {_s.Binary("bvadd", at.Offset, Smt.Const((ulong)i, 64)).Smt})").ToList();
        var read = _s.Name(parts.Count == 1 ? parts[0] : $"(concat {string.Join(" ", parts)})", ByteRanges.Bits(bytes));
        if (bytes is 4 or 8 && at.Offset.K is ulong offset && _regions[at.Mem].IsObject && _indices.Count == 0)
            _s.RememberWord(fn, offset, read, at.Mem);
        if (_indices.Count == 0 && at.Offset.K is ulong start)
            _s.LoadFloats(fn, start, bytes, read);
        return read;
    }

    // Multiplicity of one arbitrary byte, invisible to the program. Equality
    // before and after for every choice proves preservation of all duplicates.
    // An input or havoc has an unconstrained count. Stores update it exactly,
    // and a proved callee's postcondition can equate two versions. Counts fit
    // in 32 bits since the array length is a nonnegative Int32.
    Val? _countedByte;
    readonly Dictionary<(int Region, string Memory), Val> _counts = new();
    Val ByteCount(int region, string memory)
    {
        if (!_counts.TryGetValue((region, memory), out Val? count))
            _counts[(region, memory)] = count = _s.Fresh($"byteCount{_counts.Count}", 32);
        return count;
    }

    // A narrow store takes the low bytes of the original word. A wider
    // store needs enough bits to extract even its final byte.
    Val StoreBits(Val value, int bytes) => value.Number == NumberKind.Decimal
        ? PackDecimal(value)
        : _s.Resize(value, NumericModel.StoreWidth(value.Width, bytes), false);

    Val StoreByte(Val bits, int index) =>
        _s.Name($"((_ extract {ByteRanges.ByteHigh(index)} {ByteRanges.ByteLow(index)}) {bits.Smt})", 8);

    ImmutableDictionary<int, string> StoreMem(ImmutableDictionary<int, string> mem, int region, Val offset, Val v, int bytes)
    {
        CheckRowWrite(region);
        string prev = MemoryVersion(mem, region);
        string body = $"({prev} a)";
        Val? count = _countedByte is null ? null : ByteCount(region, prev);
        Val bits = StoreBits(v, bytes);
        for (int i = 0; i < bytes; i++)
        {
            Val b = StoreByte(bits, i);
            string at = _s.Binary("bvadd", offset, Smt.Const((ulong)i, 64)).Smt;
            body = $"(ite (= a {at}) {b.Smt} {body})";
            if (count is not null && _countedByte is { } counted)
            {
                string Hit(string x) => $"(ite (= {counted.Smt} {x}) #x00000001 #x00000000)";
                string removed = Hit($"({prev} {at})");
                count = _s.Name($"(bvadd (bvsub {count.Smt} {removed}) {Hit(b.Smt)})", 32);
            }
        }
        string next = _s.MemFn(body);
        if (bytes is 4 or 8 && offset.K is ulong atWord && bits.Width == bytes * 8 &&
            _regions[region].IsObject && _indices.Count == 0 && !_s.SharesDefinitions)
            _s.StoreWord(next, atWord, bits);
        if (count is not null)
            _counts[(region, next)] = count;
        if (_indices.Count == 0 && offset.K is ulong start)
            _s.StoreFloats(prev, next, start, bytes, bits);
        CarryListFields(region, prev, next, offset, bytes);
        if (v.OffsetTicks != null && bytes == 8 && !_s.SharesDefinitions)
            _storedOffsets[next] = (offset, v.OffsetTicks);
        if (v.Calendar != null && bytes * 8 == v.Width && !_s.SharesDefinitions)
            _storedCalendars[(next, offset.Smt, v.Width)] = v.Calendar;
        if (v.NullablePresence != null && bytes * 8 == v.Width && !_s.SharesDefinitions)
            _storedPresence[(next, offset.Smt, v.Width)] = v.NullablePresence;
        if (v.Number == NumberKind.Decimal && bytes == 16)
            _storedDecimals[next] = (prev, offset, v);
        return mem.SetItem(region, next);
    }

    // A load through a ref, checked; the value as the slot keeps it.
    // Into an object's or struct's fields a raw access must be one field, or
    // a whole struct read or written as that struct (ldobj, stobj, initobj
    // of its type): their layout here has no padding, so bytes across fields
    // aren't the target's. `type` is the access's struct, null for a number.
    void OneField(RefV at, int bytes, string? type)
    {
        // A struct out of raw memory: read with the layout here, which no
        // target has.
        if (type is not null && !_regions[at.Mem].Logical)
            throw new Unsupported($"a {type} in raw memory, laid out here as no target does");
        Layout? l = _regions[at.Mem].Fields;
        if (l is null)
            return;
        if (at.Offset.K is not ulong off || !FieldAt(l, off, bytes, type))
            throw new Unsupported("a raw access into an object's or struct's fields that isn't one field");
    }

    bool FieldAt(Layout l, ulong off, int bytes, string? type)
    {
        if (off == 0 && l.IsValueType && type == l.Type)
            return true;
        foreach (var fl in l.Fields)
        {
            int size = fl.Slot.Bits / 8;
            if (IsStruct(fl.Slot))
            {
                if (off >= (ulong)fl.Offset && off < (ulong)(fl.Offset + size))
                    return FieldAt(LayoutOf(fl.Slot.RequireType()), off - (ulong)fl.Offset, bytes, type);
            }
            else if ((ulong)fl.Offset == off && size == bytes && type == StructOf(fl.Slot))
                return true;
        }
        return false;
    }

    // Does this layout hold a struct of that type, at any depth?
    bool Holds(Layout l, string type) =>
        l.Fields.Any(fl => IsStruct(fl.Slot) && (fl.Slot.RequireType() == type || Holds(LayoutOf(fl.Slot.RequireType()), type)));

    // A time scalar has a logical representation even though it needs no
    // field layout. Only accesses through its own type can use those bits.
    string? StructOf(Slot slot) => slot.Number == NumberKind.Decimal ? "System.Decimal" :
        IsStruct(slot) || FrameworkTime(slot.Type) ? slot.Type : null;

    Val Load(State st, RefV at, Slot slot, Frame f, int pc, bool typed = true)
    {
        int bytes = slot.Bits / 8;
        if (slot.Kind != 's' || bytes <= 0)
            throw new Unsupported("reading something not a number through a ref");
        OneField(at, bytes, StructOf(slot));
        UseArray(st, at.Mem, f.Method, pc);
        Oblige(st, InBounds(at, bytes), "reads outside its memory", f.Method, pc);
        var memory = f.OldSites?.Contains(pc) == true ? f.LambdaEntry ?? throw new Unsupported("no entry memory for OldValue") : st.Mem;
        Val value = LoadScalar(memory, at, slot);
        return f.NoOverflow && typed ? TypedInteger(value, slot) : value;
    }

    // `type` is the slot written as, when it says more than its size.
    void Store(State st, RefV at, Val v, int bytes, Frame f, int pc, Slot? type = null)
    {
        if (bytes <= 0 || v.Span is not null || v.Ref is not null)
            throw new Unsupported("writing something not a number through a ref");
        OneField(at, bytes, v.Number == NumberKind.Decimal ? "System.Decimal" : type is null ? null : StructOf(type));
        UseArray(st, at.Mem, f.Method, pc);
        Oblige(st, InBounds(at, bytes), "writes outside its memory", f.Method, pc);
        if (_frames.Count != 0)
            CheckWrite(st, at.Mem, at.Offset, _s.Binary("bvadd", at.Offset, Smt.Const((ulong)bytes, 64)), f.Method, pc, f.Caller);
        st.Mem = StoreMem(st.Mem, at.Mem, at.Offset, v, bytes);
    }

    // Is the path still possible? Asked of Z3 while a loop unrolls.
    bool Feasible(Cond path) => Answer(path) != "unsat";

    // A retry can reach an unsupported call behind a scan that contradicts
    // an earlier assumption. Instantiate small sets of scans at each other's
    // witnesses so the solver sees that contradiction. Keep unknown paths.
    bool CallFeasible(Cond path) =>
        !_s.Nested && _indices.Count == 0 && _s.Quantifiers.Count is > 0 and <= 8
            ? Answer(path, hints: _s.QuantifierHints(witnessesOnly: true)) != "unsat"
            : Feasible(path);

    // --timeout in seconds, but a minute at most.
    static int ShortTimeout => QueryPlan.ReplaySeconds(int.TryParse(Environment.GetEnvironmentVariable("PROVE_TIMEOUT"), out int t), t);

    // Failure to settle the disjunction leaves the individual queries
    // intact. A global cancellation must still interrupt the check.
    // The default solver handles shared terms across disjuncts better
    // than the simplification pass used for individual text results.
    bool JointlyImpossible(IEnumerable<string> paths, int limitMs, string hints, string? defs = null)
    {
        try
        {
            var any = new Cond($"(or {string.Join(" ", paths)})", null);
            return Answer(any, limitMs, hints, defs, "(check-sat)") == "unsat";
        }
        catch (SolverFailure) { return false; }
    }

    // Z3's answer for a path: sat, unsat, or anything else (unknown, a
    // timeout, no z3) for no answer. A check replaces the usual tactic.
    string Answer(Cond path, int limitMs = 60000, string hints = "", string? defs = null, string? check = null)
    {
        if (path.K is bool k)
            return k ? "sat" : "unsat";
        // No answer only keeps the path.
        int seconds = ShortTimeout;
        try
        {
            string budget = $"(set-option :timeout {Math.Min(limitMs, seconds * 1000)})\n";
            string question = $"{defs ?? _s.Defs.ToString()}{hints}(assert {path.Smt})\n";
            // As for a history's obligations, try the default solver first.
            if (_machine != null && defs == null && !_s.MixedTheory)
            {
                var quick = _solver.Run($"{budget}(set-option :rlimit {QuickWork})\n{question}(check-sat)\n{NoWorkLimit}");
                if (quick.Clean && quick.Output.Trim() is "sat" or "unsat") return quick.Output.Trim();
            }
            var response = _solver.Run($"{budget}{question}{check ?? (defs == null && !TextMutation ? _s.CheckSat : "(check-sat)")}\n");
            return response.Clean ? response.Output.Trim() : "no answer";
        }
        catch (Exception e) when (e is System.ComponentModel.Win32Exception or IOException)
        {
            // No answer: the path stays, and the loop limit still ends it.
            return "no answer";
        }
    }

    Val MergeVal(Cond c, Val a, Val b)
    {
        Val v = _s.Ite(c, a, b);
        if (a.Bool is not null && b.Bool is not null && v != a && v != b)
            v = v with { Bool = _s.NonZero(v with { Bool = null }) };
        return v;
    }

    // A local of a type the check can't model fails only when it is used.
    static bool IsValueType(Module m, TypeDefinition td)
        // System.Enum derives from ValueType but is itself a reference type.
        => !td.BaseType.IsNil && m.TypeName(td.BaseType) is "System.ValueType" or "System.Enum"
           && !(m.R.StringComparer.Equals(td.Name, "Enum") && m.R.StringComparer.Equals(td.Namespace, "System"));

    bool BoxPreservesReference(string type) =>
        TrySlotOf(type) is { Type: "array" } or { Kind: 'r' or 't' or 'c' or 'D' or 'p' or 'Q' or 'u' or 'J' };

    Slot? TrySlotOf(string type)
    {
        try { return SlotOf(type); } catch (Unsupported) { return null; }
    }

    // The fields of a struct or class the assemblies define, laid out one
    // after another (a base class's first), without padding: only the
    // prover reads this layout, through ldfld, stfld and ldflda. Fields
    // hold numbers, bools, chars, enums and structs of those.
    readonly Dictionary<string, Layout?> _layouts = new();

    // Keep metadata queries on the definition, but layouts and receiver
    // types on the instantiation. Only field reads and construction use
    // owner type arguments. Generic methods still use their own arguments.
    bool ClosedFSharpClass(string type)
    {
        if (!type.EndsWith('>') || type.Contains('!')) return false;
        string open = OpenName(type);
        return open != type && (ReferenceRecord(open) && IsSealed(open) && InvariantOf(open) == null ||
            WrapperPayload(open) != null || GenericUnionRoot(open) != null);
    }

    Layout LayoutOf(string type)
    {
        if (FrameworkTime(type)) throw new Unsupported("physical layout of " + type);
        if (_opaqueTypes.Contains(type)) return OpaqueLayout(type);
        if (_layouts.TryGetValue(type, out Layout? known))
            return known ?? throw new Unsupported("a struct that holds itself: " + type);
        // A List<T> of numbers: its Count here, its elements after it in
        // its own memory (ListMember).
        if (type.StartsWith(ListPrefix, StringComparison.Ordinal) && type.EndsWith('>'))
            return _layouts[type] = ListLayout(type);
        if (type.StartsWith(NullableType + "<", StringComparison.Ordinal) && type.EndsWith('>'))
            return _layouts[type] = NullableLayout(type);
        if (StructTuple(type))
            return _layouts[type] = TupleLayout(type);
        string definition = ClosedFSharpClass(type) ? OpenName(type) : type;
        if (!world.Types.TryGetValue(definition, out var def))
            throw new Unsupported("a value of type " + type);
        if (def is not var (m, h))
            throw new Unsupported("type " + type + ", which two assemblies define");
        var td = m.R.GetTypeDefinition(h);
        string[]? arguments = definition == type ? null : FunctionalTypes(type);
        if (td.GetGenericParameters().Count != (arguments?.Length ?? 0))
            throw new Unsupported("generic type " + type);
        if ((td.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout)
            throw new Unsupported("explicit layout of " + type);
        string? baseType = td.BaseType.IsNil ? null : m.TypeName(td.BaseType);
        if (arguments != null && td.BaseType.Kind == HandleKind.TypeSpecification)
            baseType = m.R.GetTypeSpecification((TypeSpecificationHandle)td.BaseType).DecodeSignature(new TypeText(m), arguments);
        bool isValue = baseType == "System.ValueType" && type != "System.Enum";
        _layouts[type] = null;
        try { return _layouts[type] = Lay(m, td, type, baseType, isValue, arguments); }
        catch (Unsupported) { _layouts.Remove(type); throw; }
    }

    Layout Lay(Module m, TypeDefinition td, string type, string? baseType, bool isValue, string[]? arguments = null)
    {
        var fields = new List<(string, int, Slot)>();
        int size = 0;
        // (A list's elements follow its Count in its memory: a class
        // derived from it would put its fields there.)
        if (baseType is not null && baseType.StartsWith(ListPrefix, StringComparison.Ordinal))
            throw new Unsupported($"{type}, a class derived from List<T>");
        if (!isValue && baseType is not null and not "System.Object")
        {
            Layout b = LayoutOf(baseType);
            fields.AddRange(b.Fields);
            size = b.Size;
        }
        foreach (var fh in td.GetFields())
        {
            var fd = m.R.GetFieldDefinition(fh);
            if ((fd.Attributes & FieldAttributes.Static) != 0)
                continue;
            string ft = fd.DecodeSignature(new TypeText(m), arguments);
            // Layouts are shared by all nullable instantiations of a CLR
            // type. An open 'T field cannot promise a non-null reference.
            int? parameter = arguments != null && fd.DecodeSignature(new TypeText(m), null) is { } raw &&
                raw.StartsWith('!') && int.TryParse(raw.AsSpan(1), out int n) ? n : null;
            byte FieldAnnotation() => parameter != null ? (byte)2 : m.FieldNullness(fh);
            Slot slot;
            try
            {
                // Reference lists model Count for direct inputs. Keep other
                // list fields opaque until their backing storage is modelled.
                if (ft.StartsWith(ListPrefix, StringComparison.Ordinal) && ListElem(ft) == null)
                    throw new Unsupported("a non-numeric list field");
                // A C# union's field holding its case: an object of one of the
                // case types, typed as the union.
                slot = !isValue && IsImmutableSequence(ft) ? SequenceField(m, fh, ft)
                    : isValue && Primitive(ft) == "Object" && UnionCases(type) is not null
                    ? new Slot(0, 32, false, 'o') { Type = type }
                    : SlotOf(ft);
                // A class's field holding an object: its id, 32 bits.
                if (slot.Kind == 'r' && slot.Type is not null && !ft.EndsWith('&') && !isValue)
                    slot = new Slot(0, 32, false, 'o') { Type = slot.Type, Nullness = MayCarryAnnotation(ft) ? FieldAnnotation() : (byte)0 };
                // A field holding a string: its id (StringOf), 32 bits.
                else if (slot.Kind == 't')
                    slot = new Slot(0, 32, false, 'z') { Type = "System.String", Nullness = FieldAnnotation() };
                // A field holding an array: its id (ArrayFrom), 32 bits.
                // (Not yet of decimals: the arrays met in fields aren't laid
                // out as decimal storage is.)
                else if (slot is { Kind: 'S', Type: "array", Elem: "Decimal" })
                    throw new Unsupported($"field {m.R.GetString(fd.Name)} of {type}, an array of decimals");
                else if (slot is { Kind: 'S', Type: "array" })
                    slot = new Slot(0, 32, false, 'a', slot.ElemBytes) { Type = "array", Elem = slot.Elem, Nullness = FieldAnnotation() };
                // default(T) is a legal struct. It reads as None, but as an Ok
                // with a null payload, so a result stays out of structs.
                if (slot.Kind is 'p' or 'V' && (!isValue || FunctionalTypes(ft).Length == 1))
                    slot = CaseField(slot, m, i => m.FieldNullness(fh, i));
                else if (!isValue && slot.Kind == 'D' && RecordState(OpenName(type)) && OpenName(ft) == MapType)
                {
                    CheckTableTypes(FunctionalTypes(ft), immutableMap: true);
                    HashSet<string> structs = [];
                    string declared = fd.DecodeSignature(new TypeText(m, structs: structs), null);
                    slot = slot with { Bits = 32, Nullness = FieldAnnotation(),
                        NonNullElements = m.IsFSharp && RequiredMapValue(declared, structs, index => m.FieldNullness(fh, index)) };
                }
                else if (!isValue && slot.Kind == 'l' && !IsImmutableSequence(ft) && RecordState(type) &&
                    (ImmutableGraph(ft) || ReferenceListElement(FunctionalTypes(ft)[0])))
                    slot = ListSlot(slot, m, m.FieldNullness(fh, 1)) with { Bits = 64, Nullness = m.FieldNullness(fh) };
                else if (slot.Kind is not ('s' or 'o' or 'z' or 'a') && !(slot.Kind == 'l' && slot.Bits == 64))
                    throw new Unsupported($"field {m.R.GetString(fd.Name)} of {type}, of type {ft}");
            }
            catch (Unsupported) when (!isValue && OpaqueField(m, fh, type) is { } opaque)
            {
                slot = opaque;
            }
            catch (Unsupported e) when (RecordState(OpenName(type)))
            {
                string path = TypeShort(type) + "." + FieldShown(m.R.GetString(fd.Name));
                throw new Unsupported($"{path}: {e.Message}. Try a pure projection onto supported fields and check it against the original operation.");
            }
            if (parameter is int index && slot.Kind is ('o' or 'z' or 'a' or 'D') && m.FieldNullness(fh) != 2)
                slot = slot with { FieldParameter = (index, m.FieldNullness(fh) == 1 || NeverNullInFSharp(m, ft)) };
            int end = MemoryRanges.FieldEnd(size, slot.Bits);
            if (end < 0)
                throw new Unsupported($"a field layout of {type} that cannot be represented in bits");
            fields.Add((m.R.GetString(fd.Name), size, slot));
            size = end;
        }
        return new(type, Math.Max(size, isValue ? 1 : 0), isValue, fields);
    }

    // An input that may be null: when it is, in_<name>_null.
    readonly List<string> _nullInputs = new();
    Cond NullInput(string name)
    {
        _nullInputs.Add(name);
        return _s.FreshBool(name + "_null");
    }

    // Which inputs this run makes one (AliasCase of the ways they can be):
    // for each input its block, -1 for one that can't be another; inputs of
    // a block are one object, one array, or spans over one memory.
    public int AliasCase;
    public int AliasCases { get; private set; } = 1;
    public string? AliasNote => _aliases.Count == 0 ? null : string.Join(", ", _aliases);
    readonly List<string> _aliases = new();

    int[] AliasBlocks(Module m, MethodDefinitionHandle h, MethodRef self, Slot[] slots)
    {
        int n = slots.Length;
        var none = Enumerable.Repeat(-1, n).ToArray();
        // Objects of class types, and spans and arrays. Spans that are only
        // read may be taken as separate: every value one memory could give,
        // two give too. Arrays may not: their references can be compared
        // (xs == ys, a field holding both). ([SeparateInputs]: the spec's
        // API requires them separate.)
        bool separate = m.HasAttribute(h, "SeparateInputsAttribute");
        bool spans = WritesMemory(self) && !separate;
        // (Many arrays only read: the ways they can be one grow fast (6:
        // 203). Taken as separate instead, and two of them compared by
        // reference is refused (_arraysApart).)
        bool arrays = spans || !separate && Enumerable.Range(0, n).Count(i => slots[i] is { Kind: 'S', Type: "array" }) <= 4;
        _arraysApart = !separate && !arrays;
        // A class constructor's object is new: none of its arguments.
        var md = m.R.GetMethodDefinition(h);
        bool newThis = !md.Attributes.HasFlag(MethodAttributes.Static) && m.R.GetString(md.Name) == ".ctor";
        var candidates = Enumerable.Range(0, n).Where(i => !(newThis && i == 0) && (
            // Addresses of shared objects can already be equal.
            slots[i].Kind == 'r' && slots[i].Type is string type && !LayoutOf(type).IsValueType && SharedOf(type) == null
            || slots[i] is { Kind: 'Q', Type: StringList }
            || slots[i].Kind == 'D' && MutableTable(slots[i].RequireType())
            || slots[i].Kind == 'S' && (spans || slots[i].Type == "array" && arrays))).ToList();
        var declared = md.DecodeSignature(new TypeText(m), null).ParameterTypes;
        string Declared(int i) => i - (n - declared.Length) is >= 0 and var p ? declared[p] : "";
        bool CanBeOne(int a, int b)
        {
            Slot x = slots[a], y = slots[b];
            if (x.Kind != y.Kind)
                return false;
            if (x.Kind is 'D' or 'Q')
                return x.Type == y.Type;
            if (x.Kind == 'r' && DifferentCollections(Declared(a), Declared(b))) return false;
            if (x.Kind == 'S')
                // Arrays are one only as the runtime lets one array be seen
                // as the other: the same element type, or integers of one
                // size (int[] and uint[], an enum's and its underlying type's);
                // not bool[] and byte[]. A span can be over anything.
                return x.Type != "array" || y.Type != "array" || ArrayElem(x.Elem) == ArrayElem(y.Elem);
            string left = x.RequireType(), right = y.RequireType();
            return left == right || Related(left, right) || Related(right, left);
        }
        // Every way to split the candidates into blocks of inputs that can
        // be one (restricted growth strings), in a fixed order: case 0 is
        // all separate.
        var cases = new List<int[]>();
        var assign = new int[candidates.Count];
        void Split(int k, int blocks)
        {
            if (cases.Count > 64)
                throw new Unsupported("inputs that can be one another in more than 64 ways");
            if (k == candidates.Count)
            {
                var c = (int[])none.Clone();
                for (int t = 0; t < k; t++)
                    c[candidates[t]] = assign[t];
                cases.Add(c);
                return;
            }
            for (int b = 0; b <= blocks; b++)
            {
                bool fits = true;
                for (int t = 0; t < k && fits; t++)
                    if (assign[t] == b && !CanBeOne(candidates[t], candidates[k]))
                        fits = false;
                if (!fits)
                    continue;
                assign[k] = b;
                Split(k + 1, Math.Max(blocks, b + 1));
            }
        }
        Split(0, 0);
        AliasCases = cases.Count;
        return cases[AliasCase];
    }

    // Signatures give primitives short names. A user type with the same
    // name could change both the element width and which arrays alias.
    void CheckElementName(string type)
    {
        string p = Primitive(type);
        if (world.AmbiguousStorage.Contains(type))
            throw new Unsupported("ambiguous element type " + type);
        if ((p is "Half" or "Decimal" || Enum.TryParse<PrimitiveTypeCode>(p, out _))
            && (world.GlobalReferences.Contains(type) || world.Types.TryGetValue(type, out var def)
                && (type == p || def is null || world.Enums.ContainsKey(type)
                    || !world.Types.TryGetValue("System.Object", out var core) || core?.M != def.Value.M)))
            throw new Unsupported("ambiguous element type " + type);
    }

    // An array element type as the runtime matches arrays: signed and
    // unsigned integers of one size alike, an enum as its underlying type.
    string ArrayElem(string? elem)
    {
        if (elem is null) throw new Unsupported("missing array element type");
        CheckElementName(elem);
        // Resolve the full enum name before shortening primitive names.
        // System.Tiny and a global row Tiny can have different widths.
        elem = Primitive(world.Enums.GetValueOrDefault(elem, elem));
        return elem switch { "SByte" => "Byte", "Int16" => "UInt16", "Int32" => "UInt32", "Int64" => "UInt64", "IntPtr" => "UIntPtr", _ => elem };
    }

    // Can a value of type `type` be one of type `of`: the same class, a
    // class derived from it, object, or an interface that a class of the
    // other type implements or could (a type not read: yes).
    bool Related(string type, string of)
    {
        // A sealed F# class cannot share an instance with a different
        // concrete class, including another instantiation of the record.
        if (type != of && (ClosedFSharpClass(type) || ClosedFSharpClass(of)))
        {
            string other = ClosedFSharpClass(type) ? of : type;
            if (ClosedFSharpClass(other)) return false;
            if (other is not ("Object" or "System.Object") && world.Types.GetValueOrDefault(other) is { } def &&
                (def.M.R.GetTypeDefinition(def.H).Attributes & TypeAttributes.Interface) == 0) return false;
        }
        // Closed List<T> types with different element types are distinct.
        // Subclasses and interfaces can still match a list input.
        static bool IsList(string t) => t.StartsWith(ListPrefix, StringComparison.Ordinal);
        if (IsList(type) || IsList(of))
        {
            if (type == of || type == "System.Object" || of == "System.Object")
                return true;
            string other = IsList(type) ? of : type;
            if (IsList(other))
                return false;
            // A type test needn't lay out the subclass, so the layout
            // refusal alone doesn't exclude an instance of it here.
            string list = IsList(type) ? type : of;
            return Derives(other, list) || !world.Types.TryGetValue(other, out var xd) || xd is not var (xm, xh)
                || (xm.R.GetTypeDefinition(xh).Attributes & TypeAttributes.Interface) != 0;
        }
        if (of == "System.Object" || !world.Types.TryGetValue(of, out var od) || od is not var (om, oh))
            return true;
        bool ofInterface = (om.R.GetTypeDefinition(oh).Attributes & TypeAttributes.Interface) != 0;
        if (!world.Types.TryGetValue(type, out var td0) || td0 is not var (tm0, th0))
            return true;
        bool typeInterface = (tm0.R.GetTypeDefinition(th0).Attributes & TypeAttributes.Interface) != 0;
        if (ofInterface && typeInterface)
            return true;  // a class can implement both
        // An interface and a class: the class (or one derived from it, if
        // it isn't sealed) implements it.
        if (ofInterface)
            return !IsSealed(type) || Implements(type, of);
        if (typeInterface)
            return !IsSealed(of) || Implements(of, type);
        // Two classes: one derived from the other, either way.
        return Derives(type, of) || Derives(of, type);
    }

    // Is `type` the class `of` or derived from it (a base not read: maybe)?
    bool Derives(string type, string of)
    {
        for (string? t = type; t is not null;)
        {
            if (t == of)
                return true;
            if (!world.Types.TryGetValue(t, out var d) || d is not var (dm, dh))
                return true;
            var bt = dm.R.GetTypeDefinition(dh).BaseType;
            t = bt.IsNil ? null : dm.TypeName(bt);
        }
        return false;
    }

    bool IsSealed(string type)
        => world.Types.TryGetValue(type, out var d) && d is var (dm, dh)
           && (dm.R.GetTypeDefinition(dh).Attributes & TypeAttributes.Sealed) != 0;

    // Does this class (or a base) implement the interface, directly or
    // through another interface? A type not read: yes.
    bool Implements(string type, string iface, int depth = 0)
    {
        if (depth > 32)
            return true;
        for (string? t = type; t is not null;)
        {
            if (t == iface)
                return true;
            if (!world.Types.TryGetValue(t, out var d) || d is not var (dm, dh))
                return true;
            var td = dm.R.GetTypeDefinition(dh);
            // A COM class's object, or an IDynamicInterfaceCastable one,
            // is any interface it says at run time.
            if ((td.Attributes & TypeAttributes.Import) != 0)
                return true;
            foreach (var ih in td.GetInterfaceImplementations())
            {
                string name = dm.TypeName(dm.R.GetInterfaceImplementation(ih).Interface);
                if (name == iface || name == Idic || name.Contains('<') || Implements(name, iface, depth + 1))
                    return true;
            }
            t = td.BaseType.IsNil ? null : dm.TypeName(td.BaseType);
        }
        return false;
    }

    // A struct (not a number, bool or enum): its bytes are laid out by
    // LayoutOf, with no padding.
    bool IsStruct(Slot slot) => slot.Kind == 's' && slot.Type is not null && slot.Type != "Boolean" && !FrameworkTime(slot.Type) && !world.Enums.ContainsKey(slot.Type);

    // Whether a method's return (seq 0) or parameter (seq 1..) of this
    // reference type is never null: F#'s rule (NeverNullInFSharp), or a
    // nullable annotation without `?` (`Order`, not `Order?`). The method's
    // proof assumes it of a parameter and checks it of what it returns; a
    // caller must pass one and may rely on the other. A nullable-oblivious
    // method (no annotations) says nothing.
    // `type` is the type at the call (generic arguments put in), `declared`
    // the one in the signature: an annotation says nothing of a type
    // parameter (`T` may be `string?`), F#'s unit (passed as null) or a
    // struct (a span of a null array is empty, not null).
    // An explicit `T | null` (2) wins over F#'s rule.
    bool DeclaredNonNull(MethodRef method, int seq, string type, string? declared = null)
    {
        byte nullness = MayCarryAnnotation(declared ?? type) ? method.M.Nullness(method.H, seq) : (byte)0;
        return nullness == 1 || nullness != 2 && (NeverNullInFSharp(method.M, type)
            || method.M.IsFSharp && (IsTable(type) && !MutableTable(type) || IsFSharpList(type)
                || IsChoiceType(type)));
    }

    bool MayCarryAnnotation(string? type)
    {
        if (type is null || type.StartsWith('!') || type.EndsWith('&') || type.EndsWith('*'))
            return false;
        if (IsImmutableArray(type)) return false;
        if (IsTable(type) || IsImmutableSequence(type) || type.StartsWith(ListType + "<", StringComparison.Ordinal) || IsChoiceType(type) || type == "array" || type.EndsWith("[]", StringComparison.Ordinal))
            return true;
        string name = type.Split('<')[0];
        if (name is "Unit" or "Microsoft.FSharp.Core.Unit" or "System.Span`1" or "System.ReadOnlySpan`1" or "Span`1" or "ReadOnlySpan`1"
            // F#'s option: None is null, whatever a byte says.
            or "Microsoft.FSharp.Core.FSharpOption`1" or "FSharpOption`1")
            return false;
        if (world.Types.TryGetValue(OpenName(type), out var def) && def is var (dm, dh))
            // A union with UseNullAsTrueValue (Option-like) is null for a case.
            return !IsValueType(dm, dm.R.GetTypeDefinition(dh))
                && !dm.Has(dm.R.GetTypeDefinition(dh).GetCustomAttributes(), "CompilationRepresentationAttribute");
        // One it can't place (a struct of the BCL's, say) carries none: a
        // generic struct's first byte would be its type argument's.
        try { return SlotOf(type) is { Kind: 'r' or 't' } or { Type: "array" }; }
        catch (Unsupported) { return false; }
    }

    // F# code can't make null of a type F# defined (a record, union or
    // class) unless it is marked [<AllowNullLiteral>]; arrays and types from
    // C# it can.
    bool NeverNullInFSharp(Module m, string type)
        => m.IsFSharp && world.Types.TryGetValue(ClosedFSharpClass(type) ? OpenName(type) : type, out var def) && def is var (dm, dh) && dm.IsFSharp
           && !dm.Has(dm.R.GetTypeDefinition(dh).GetCustomAttributes(), "AllowNullLiteralAttribute")
           // A union with UseNullAsTrueValue (Option-like) is null for a case.
           && !dm.Has(dm.R.GetTypeDefinition(dh).GetCustomAttributes(), "CompilationRepresentationAttribute");

    // The field a ldfld, stfld or ldflda names: its layout and place.
    (Layout Of, int Offset, Slot Slot) Field(Module m, int token, Frame? frame = null)
    {
        string full = FieldName(m, token);
        if (frame is { TypeArgs.Length: > 0 } && full.Contains('!') &&
            MetadataTokens.EntityHandle(token) is { Kind: HandleKind.MemberReference } handle)
        {
            var mr = m.R.GetMemberReference((MemberReferenceHandle)handle);
            if (mr.Parent.Kind == HandleKind.TypeSpecification &&
                (RecordState(OpenName(FieldOwner(full))) || WrapperPayload(OpenName(FieldOwner(full))) != null ||
                 GenericUnionRoot(OpenName(FieldOwner(full))) != null))
            {
                var owner = m.R.GetTypeSpecification((TypeSpecificationHandle)mr.Parent);
                full = Subst(owner.DecodeSignature(new TypeText(m), frame.TypeArgs), frame.TypeArgs) + "::" + m.R.GetString(mr.Name);
            }
        }
        int at = full.LastIndexOf("::", StringComparison.Ordinal);
        Layout l = LayoutOf(full[..at]);
        string name = full[(at + 2)..];
        // The class's own fields come after its bases': searched first, so
        // a field that hides a base's of the same name is its own.
        for (int i = l.Fields.Count - 1; i >= 0; i--)
            if (l.Fields[i].Name == name)
                return (l, l.Fields[i].Offset, l.Fields[i].Slot);
        throw new Unsupported("field " + full);
    }

    Slot SlotOf(string type)
    {
        // Only a field or a constructor's parameter holds an opaque object.
        if (_opaqueTypes.Contains(type))
            return _keptParameters.Contains(type) ? new(0, 0, false, 'r') { Type = type } : throw new Unsupported("a value of type " + type);
        if (_grid != null && type is "Char[][]" or "Prove/CellSet" ||
            _integerGrid != null && type == "Int32[][]")
            return new(0, 0, false, 'G') { Type = type };
        if (type.EndsWith('&'))
            return new(0, 0, false, 'r');
        if (FrameworkTime(type)) return type == DateOnlyType ? new Slot(32, 32, true) { Type = type }
            : new Slot(64, 64, true) { Type = type };
        if (type == TokenType) return new Slot(0, 0, false, 'k') { Type = type };
        if (type.StartsWith(CellType + "<", StringComparison.Ordinal))
            return new Slot(0, 0, false, 'C') { Type = type };
        if (_execution?.Method.M.IsFSharp == true && OpenName(type) is AsyncType or ActivationType)
            return new Slot(0, 0, false, 'W') { Type = type };
        // A compiled F# unit argument is represented by null.
        if (type == "Microsoft.FSharp.Core.Unit" && _execution?.Method.M is { IsFSharp: true }
            && (!world.Types.TryGetValue(type, out var unit) || unit?.M.Name == "FSharp.Core"))
            return new(0, 0, false, 'u');
        if (type is "String[]" or StringList)
        {
            CheckElementName("String");
            return new Slot(0, 0, false, 'Q') { Type = type };
        }
        // A local can hold the exact builder created by newobj. No
        // layout is provided for arbitrary incoming lists of records.
        if (type.StartsWith(ListPrefix, StringComparison.Ordinal) && type.EndsWith('>') &&
            ReferenceRecord(type[ListPrefix.Length..^1]))
            return new Slot(0, 0, false, 'r') { Type = type };
        if (type == StackType + "<" + TextValuePair + ">" || type == StackType + "<" + TextReferencePair + ">")
            return new(0, 0, false, 'D') { Type = type };
        if (type == StringRows || IsTable(type) || QueueModel.ForType(type) != null)
            return new(0, 0, false, 'D') { Type = type };
        if (IsImmutableSequence(type))
        {
            CodeOf(FunctionalTypes(type)[0]);
            return new(0, 0, false, 'l') { Type = type };
        }
        if (IsFSharpList(type))
            return new(0, 0, false, 'l') { Type = type };
        if (IsChoiceType(type))
        {
            ChoiceType(type);
            return new(0, 0, false, 'J') { Type = type };
        }
        if (type.StartsWith(ValueOptionType + "<", StringComparison.Ordinal) || type.StartsWith(ResultType + "<", StringComparison.Ordinal))
            return new(0, 0, false, 'V') { Type = type };
        if (type.StartsWith(OptionType + "<", StringComparison.Ordinal))
            return new(0, 0, false, 'p') { Type = type };
        if (type == TextReferencePair || ReferenceTuple(type) && _execution?.Method.M.IsFSharp == true)
            return new(0, 0, false, 'P') { Type = type };
        if (ClosureModelled(type) || type.StartsWith(OptimizedPrefix, StringComparison.Ordinal)
            || type.StartsWith(FunctionType + "<", StringComparison.Ordinal))
            return new(0, 0, false, 'c') { Type = type };
        if (type is "String" or "System.String")
        {
            CheckElementName(type);
            return new(0, 0, false, 't', 2);
        }
        // A one-dimensional array: kept as a span is (an input
        // may be null: its Val carries that).
        if (type.EndsWith("[]", StringComparison.Ordinal) && !type.EndsWith("[][]", StringComparison.Ordinal))
            return ArraySlot(type[..^2]);
        if (type.StartsWith("System.Span`1<", StringComparison.Ordinal) || type.StartsWith("System.ReadOnlySpan`1<", StringComparison.Ordinal))
        {
            string elem = type[(type.IndexOf('<') + 1)..^1];
            return new(0, 0, false, 'S', SpanItemBytes(elem)) { Elem = Primitive(elem) };
        }
        string p = Primitive(type);
        // An ambiguous scalar width could exclude a real input before
        // its value reaches an allocation check. Check fields and direct
        // parameters alike, before resolving a short name as an enum.
        if (p != "Object" || world.Enums.ContainsKey(type))
            CheckElementName(type);
        if (world.Enums.TryGetValue(type, out string? underlying))
            return ScalarSlot(Primitive(underlying)) with { Type = type };
        // object: a reference to an object of any type.
        if (type == "System.Collections.IEqualityComparer" && _machine != null)
            return new Slot(0, 0, false, 'r') { Type = type };
        if (p == "Object")
            return new Slot(0, 0, false, 'r') { Type = "System.Object" };
        if (p == "Boolean")
            return ScalarSlot(p) with { Type = "Boolean" };
        if (PrimitiveRules.Scalar(p) || type is "System.Half" or "System.Decimal" || p.EndsWith('*'))
            return ScalarSlot(p);
        // A class: a ref to its object (not laid out here: a class may hold
        // a reference to its own type). A struct: its bytes as one number.
        if (world.Types.TryGetValue(type, out var td) && td is var (tm, th) && !IsValueType(tm, tm.R.GetTypeDefinition(th)))
            return new Slot(0, 0, false, 'r') { Type = type };
        Layout l = LayoutOf(type);
        return l.IsValueType ? new Slot(ByteRanges.Bits(l.Size), ByteRanges.Bits(l.Size), false) { Type = type } : new Slot(0, 0, false, 'r') { Type = type };
    }

    // "System.Int32" (a type token) and "Int32" (a signature) alike.
    static string Primitive(string type)
        => type.StartsWith("System.", StringComparison.Ordinal) && type.IndexOf('.', 7) < 0 && type.IndexOf('`') < 0 ? type[7..] : type;

    int SizeOf(string type)
    {
        CheckElementName(type);
        return PrimitiveSize(type);
    }

    int PrimitiveSize(string type)
    {
        string p = Primitive(type);
        int size = ScalarLayout.Size(p, type == "System.Decimal", p.EndsWith('*'), nativeWidth);
        // Struct layout here has no padding, so its size isn't the CLR's.
        return size != 0 ? size : throw new Unsupported("the size of " + p);
    }

    Slot ScalarSlot(string type)
    {
        int width = NumericCalls.FloatWidth(type);
        if (width != 0) return new(width, width, false, Number: NumberKind.Float);
        if (type == "Decimal") return new(128, 128, false, Number: NumberKind.Decimal);
        bool native = ScalarLayout.Native(type, type.EndsWith('*'));
        int bits = ScalarLayout.IntegerBits(type, native, nativeWidth);
        if (bits == 0) throw new Unsupported("a value of type " + type);
        return new(ScalarLayout.StackBits(bits, native), bits, PrimitiveRules.Signed(type));
    }

    // A ref's byte offset after arithmetic: addresses are native-width, so on
    // a 32-bit target it wraps at 2^32, as the pointer would.
    Val Wrap(Val offset) => nativeWidth >= 64 ? offset :
        offset.K is ulong k ? Smt.Const(WordOperations.WrapOffset(k, nativeWidth), 64) :
        _s.Resize(_s.Resize(offset, nativeWidth, false), 64, false);

    string Where(MethodRef m, int pc) => $"{Short(m.Key)} IL_{pc:x4}";

    // <PrivateImplementationDetails>::Throw...: what C# calls when a switch
    // expression matches nothing, and for other throws it shares.
    static bool CompilerThrowHelper(Callee callee)
    {
        if (callee.Def is not { } d)
            return false;
        var md = d.M.R.GetMethodDefinition(d.H);
        var td = d.M.R.GetTypeDefinition(md.GetDeclaringType());
        if (d.M.R.GetString(td.Name) != "<PrivateImplementationDetails>"
            || !d.M.R.GetString(md.Name).StartsWith("Throw", StringComparison.Ordinal) || md.RelativeVirtualAddress == 0)
            return false;
        // One that always throws: no ret in its body.
        var il = d.M.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
        while (il.RemainingBytes > 0)
        {
            int op = il.ReadByte();
            if (op == 0xFE)
                op = 0xFE00 | il.ReadByte();
            var code = (ILOpCode)op;
            if (code == ILOpCode.Ret)
                return false;
            if (code == ILOpCode.Switch)
            {
                IlDecoder.SkipSwitch(ref il);
                continue;
            }
            il.Offset += OperandSize(code);
        }
        return true;
    }

    // Quantifiers introduced by replaying a postcondition at a call site.
    readonly HashSet<string> _calleeQuantifiers = new();
    int _quiet;
    // Checks skipped while quiet that might have failed.
    int _quietDoubts;
    // A string member's check whose failure throws: reported (Oblige), and
    // the path goes on where it holds. In a constructor's replay a throw
    // makes no object: the path only narrows, no doubt.
    void StringThrows(State st, Cond ok, string what, Frame f, int pc, string? exception = null,
        string? stopsScan = null)
    {
        if (_constructing == 0 && exception != null && TracksExceptions(f, pc))
        {
            ExceptionCheck(st, ok, exception, what, f, pc);
            return;
        }
        if (_constructing == 0)
            Oblige(st, ok, what, f.Method, pc, stopsScan: stopsScan, exception: exception);
        else if (ok.K != true)
            _replayNarrowed++;
        st.Path = _s.And(st.Path, ok);
    }
    // String checks a constructor's replay narrowed on (Constructed then
    // asks that some way it returns can happen at all).
    int _replayNarrowed;

    void Oblige(State st, Cond prop, string what, MethodRef m, int pc, string? stopsScan = null, ProofCaller? caller = null,
        bool blocksComparison = true, string? exception = null, (string Name, Slot Slot)[]? setupArguments = null)
    {
        var action = ProofRules.Obligation(prop.K == true, st.Path.K == false, _quiet);
        if (action == ObligationAction.Discard) return;
        if (action == ObligationAction.Doubt)
        {
            _quietDoubts++;
            return;
        }
        _obligations.Add(new(st.Path, prop, what, Where(m, pc), m, pc, stopsScan, caller, st.Trace, BlocksComparison: blocksComparison,
            PredicateIndex: _indices.TryPeek(out var index) ? index : null, RuntimeException: exception, SetupArguments: setupArguments,
            NullThrow: exception == "System.NullReferenceException" && _indices.Count == 0 &&
                _compareMutation && _mutation?.Slot is { Index: -1, Type: "String" }));
    }

    // Two operands of one width: IL lets int32 meet a native int.
    (Val, Val) Same(Val a, Val b)
    {
        if (a.Number != b.Number || a.Number == NumberKind.Decimal)
            throw new Unsupported("IL arithmetic on incompatible numbers");
        if (a.Width == b.Width) return (a, b);
        if (a.Number == NumberKind.Float)
            throw new Unsupported("mixed floating-point widths");
        int w = Math.Max(a.Width, b.Width);
        return (_s.Resize(a, w, true), _s.Resize(b, w, true));
    }

    Val CheckedArithmetic(string kind, Val a, Val b, bool signed, State st, Frame f, int pc)
    {
        // Exact result in twice the width, then: does it fit?
        int w = a.Width;
        int wide = OverflowMath.ExactArithmeticWidth(w);
        Val wa = _s.Resize(a, wide, signed), wb = _s.Resize(b, wide, signed);
        if (f.Root && signed) _inference?.Observe("bv" + kind, a, b);
        Val exact = _s.Binary("bv" + kind, wa, wb);
        Val res = _s.Resize(exact, w, false);
        if (st.Trace != null) Record(st, new(pc, "bv" + kind, res, a, b, Type: new Slot(w, w, signed)));
        NumericGuard(st, _s.Compare("=", _s.Resize(res, wide, signed), exact),
            "overflows (checked arithmetic)", f, pc, "System.OverflowException");
        return f.NoOverflow ? res with { View = ScalarLayout.ViewOf(signed) } : res;
    }

    void Step(Module m, Frame f, State st, Action<State> add, List<Return> rets, Action<State, string>? taskFault = null)
    {
        // A helper called while evaluating a clause inherits its context,
        // even when the helper has no contract block of its own.
        if (!_tracksEffects || _inEffectClause || st.Pc >= f.BlockEnd)
        {
            StepCore(m, f, st, add, rets, taskFault);
            return;
        }
        _inEffectClause = true;
        try { StepCore(m, f, st, add, rets, taskFault); }
        finally { _inEffectClause = false; }
    }

    void StepCore(Module m, Frame f, State st, Action<State> add, List<Return> rets, Action<State, string>? taskFault)
    {
        MethodRef method = f.Method;
        Slot[] argSlots = f.ArgSlots, locals = f.LocalSlots;
        int pc = st.Pc;
        var r = f.Il;
        r.Offset = pc;
        int op = r.ReadByte();
        if (op == 0xFE)
            op = 0xFE00 | r.ReadByte();
        var edit = _mutation?.Scope is { } scope ? ClauseEdit(f, pc, scope) : BodyEdit(method, pc);
        if (edit != null)
        {
            if (edit.ComparisonOperator == null) _mutationApplied = true;
            if (edit.Opcode is { } replacement) op = (int)replacement;
        }
        var code = (ILOpCode)op;
        var stack = st.Stack;
        // The interpolation model has no general object[] storage. Keep
        // the capture on the stack until the printer consumes it.
        if (stack.Count > 0 && stack[^1].Format is { } capture)
        {
            bool duplicated = stack.Count > 1 && ReferenceEquals(stack[^1], stack[^2]);
            bool complete = capture.Holes.Length + 1 == capture.Literals.Length;
            if (duplicated ? code is not (>= ILOpCode.Ldc_i4_0 and <= ILOpCode.Ldc_i4)
                : code != (complete ? ILOpCode.Ldnull : ILOpCode.Dup))
                throw new Unsupported("an F# interpolation capture used outside its initializer");
        }
        if (st.Zero != null && RegionInstruction(m, f, st, code, ref r, add))
        {
            if (code is not (ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj)) Next();
            return;
        }
        // RegionInstruction handled direct stores into the generated frame.
        // Any use beyond a local store can expose the object to an alias.
        if (world.ZeroPromotionOom && code is not (ILOpCode.Stloc or ILOpCode.Stloc_s or
            >= ILOpCode.Stloc_0 and <= ILOpCode.Stloc_3))
            foreach (var v in stack)
                if (v.Clo is { } captured) captured.UnusedIn = null;
        if ((st.Caught != null || f.CatchResults) && stack.Any(v => v.CaughtType != null) && ExceptionInstruction(m, st, code, ref r))
        {
            Next();
            return;
        }
        Val Pop(bool allowStackPointer = false)
        {
            Val v = stack[^1];
            if (v.StackPointer && !allowStackPointer)
                throw new Unsupported("a native stack address used as a value");
            stack.RemoveAt(stack.Count - 1);
            return v;
        }
        void Push(Val v)
        {
            if (_machineLiterals is { Count: < 8 } literals && code is >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i8
                && v.K is ulong literal)
                literals.Add(ConstantBits.SignExtend(literal, v.Width));
            if (_inference is { } data && v is { K: ulong k, Number: NumberKind.Bits }
                && ExecutionRules.ObserveConstant(data.Constants.Count, f.Root, data.Discovery,
                    f.Pass is { CallSite: not null, After: false }, v.Width))
                data.Constants.Add(ConstantBits.SignExtend(k, v.Width));
            stack.Add(v);
        }
        void Next() { st.Pc = r.Offset; add(st); }

        // An instruction that needs to know which object a reference is
        // (its field, its type, the override it calls): with one that is one
        // of several, the path splits first, one per object, and each runs it.
        int virtualDepth = code == ILOpCode.Callvirt ? CallvirtThis() : -1;
        Slot IntegerLoad() => new(ScalarLayout.LoadWidth(op, nativeWidth), ScalarLayout.LoadBits(op, nativeWidth), IlRules.SignedLoad(op));
        int CallvirtThis()
        {
            var peek = r;
            var c = world.Resolve(m, MetadataTokens.EntityHandle(peek.ReadInt32()));
            return c.HasThis ? c.Sig.ParameterTypes.Length : -1;
        }
        int receiverIndex = InstructionStream.Receiver(op, stack.Count, virtualDepth);
        if (receiverIndex >= 0 && stack[receiverIndex] is { Obj: not null, Ref: null } one)
        {
            Split(st, one, add, method, pc);
            return;
        }
        // An array that is one of several passed to a call (a callee's
        // contract, a member handled by name: each takes a span): split.
        // (A span's member takes its span by address: the local's.)
        Val Held(Val v) => v.Held is { Index: >= 0 } hv ? (hv.IsArg ? st.Args[hv.Index] : st.Locals[hv.Index]) : v;
        if (InstructionEffects.CallSite((int)code) && stack.Any(v => v.StackPointer || IsArrayRef(Held(v))))
        {
            var peek = r;
            var c = world.Resolve(m, MetadataTokens.EntityHandle(peek.ReadInt32()));
            int count = InstructionStream.ArgumentWindow(c.Sig.ParameterTypes.Length, c.HasThis, op, stack.Count);
            for (int i = 1; i <= count; i++)
                if (stack[^i].StackPointer)
                    throw new Unsupported("passing a native stack address to a call");
                else if (IsArrayRef(Held(stack[^i])))
                {
                    Split(st, Held(stack[^i]), add, method, pc);
                    return;
                }
        }
        st.Resolved = false;

        void Branch(Cond c, int target)
        {
            int fall = r.Offset;
            void Continue(State path, int dest)
            {
                VisitEdge(f, pc, dest, path.Path);
                if (path.Trace != null && f.Pass is not { After: true } && pc >= f.BlockEnd)
                    Record(path, new(pc, "Branch", Index: dest));
                path.Pc = dest;
                add(path);
            }
            if (c.K == true) { Continue(st, target); return; }
            if (c.K == false) { Continue(st, fall); return; }
            Continue(st.Fork(target, _s.And(st.Path, c)), target);
            st.Path = _s.And(st.Path, _s.Not(c));
            Continue(st, fall);
        }

        int Target(bool shortForm)
        {
            int delta = shortForm ? r.ReadSByte() : r.ReadInt32();
            return InstructionStream.Target(r.Offset, delta, r.Length);
        }

        Val Arith(string op, bool checkDiv, bool signed)
        {
            Val b = Pop(allowStackPointer: true), a = Pop(allowStackPointer: true);
            if (a.Ref is not null || b.Ref is not null)
            {
                if (a.Ref is not null && _regions[a.Ref.Mem].Logical || b.Ref is not null && _regions[b.Ref.Mem].Logical)
                    throw new Unsupported("arithmetic on a ref into an object's or struct's fields, laid out here as no target does");
                var action = SymbolicRules.PointerArithmetic(op, a.Ref != null, b.Ref != null,
                    a.Width, b.Width, a.Ref?.Mem == b.Ref?.Mem);
                bool stackPointer = a.StackPointer || b.StackPointer;
                if (stackPointer && action == PointerOp.Distance)
                    throw new Unsupported("subtracting native stack addresses");
                if (action == PointerOp.Distance)
                    return _s.Resize(_s.Binary("bvsub", a.Ref!.Offset, b.Ref!.Offset), nativeWidth, true);
                if (action == PointerOp.Unsupported)
                    throw new Unsupported("arithmetic on refs of " + op);
                var pointer = (action == PointerOp.AddRight ? b.Ref : a.Ref)!;
                var delta = action == PointerOp.AddRight ? a : b;
                var offset = Wrap(_s.Binary(op, pointer.Offset, _s.Resize(delta, 64, true)));
                return new("ref", 0, null, Ref: new(pointer.Mem, offset)) { StackPointer = stackPointer };
            }
            (a, b) = Same(a, b);
            if (a.Number == NumberKind.Float) return FloatArithmetic(op, a, b);
            if (checkDiv)
            {
                // Record the exception, then continue only where .NET produces
                // a value. SMT division is also defined on throwing inputs.
                NumericGuard(st, _s.Not(_s.Compare("=", b, Smt.Const(0, b.Width))), "divides by zero", f, pc, "System.DivideByZeroException");
                if (signed)
                {
                    Cond overflow = _s.And(_s.Compare("=", a, Smt.Const(NumericModel.SignMask(a.Width), a.Width)),
                        _s.Compare("=", b, Smt.Const(ulong.MaxValue, b.Width)));
                    NumericGuard(st, _s.Not(overflow), "divides MinValue by -1", f, pc, "System.OverflowException");
                }
            }
            if (f.Root && _inference != null) _inference.Observe(op, a, b);
            if (f.NoOverflow && ExecutionRules.CanWrap(op))
                return UncheckedArithmetic(st, f, pc, op, a, b, ReceivingView(f, r));
            var value = _s.Binary(op, a, b);
            if (f.NoOverflow && checkDiv) value = value with { View = ScalarLayout.ViewOf(signed) };
            if (st.Trace != null && ExecutionRules.TraceArithmetic(op))
                Record(st, new(pc, op, value, a, b));
            return value;
        }

        Val Shift(string op)
        {
            Val count = Pop(), a = Pop();
            Oblige(st, _s.Compare("bvult", count, Smt.Const((ulong)a.Width, count.Width)), "shifts by the width or more", method, pc);
            count = _s.Resize(count, a.Width, false);
            return _s.Binary(op, a, count);
        }

        Cond Cmp(string op)
        {
            Val b = Pop(), a = Pop();
            // A reference against null: `x == null` (ceq) or `x != null`
            // (cgt.un, bne.un).
            // StoreTo keeps null arrays as empty memory marked "null".
            // A real empty span is a value, even when made from null.
            bool NullRef(Val v) => ExecutionRules.NullReference(v.IsNullLiteral, v.Smt == "null",
                v.Smt == "null" && v.Span is { } sp && sp.Mem == EmptyRegion(), v.Null?.K == true);
            if (NullRef(a) || NullRef(b))
            {
                Cond isNull = _s.And(Smt.NullOf(a), Smt.NullOf(b));
                return op switch
                {
                    "=" => isNull,
                    "bvugt" or "bvult" => _s.Not(isNull),
                    _ => throw new Unsupported("comparing a reference with null by " + op),
                };
            }
            if (IsGridOrRow(a) || IsGridOrRow(b))
                throw new Unsupported("integer grid reference identity");
            // The two executions share a representative of each immutable
            // value. Equal values need not preserve reference sharing.
            if (_valueInputs && (a.Option != null || b.Option != null || a.Span != null || b.Span != null ||
                a.Ref != null || b.Ref != null || a.Obj != null || b.Obj != null))
                throw new Unsupported("[Deterministic] cannot compare reference identity for equal input values");
            // Original field descriptors are object identities. A synthetic
            // descriptor for a persistent edit only denotes the contents.
            if (op == "=" && !_valueInputs && _storedMaps.Count == 0
                && a.Table?.Descriptor is { } firstMap && b.Table?.Descriptor is { } secondMap)
                return _s.Compare("=", _s.Ite(Smt.NullOf(a), ZeroIndex, firstMap), _s.Ite(Smt.NullOf(b), ZeroIndex, secondMap));
            if (op == "=" && a.Table is { HashSetKey: not null } left && b.Table is { HashSetKey: not null } right)
            {
                Cond x = Smt.NullOf(a), y = Smt.NullOf(b);
                Cond same = _s.And(x, y);
                return left.Region == right.Region ? _s.Or(same, _s.Not(_s.Or(x, y))) : same;
            }
            if (op == "=" && a.Choice != null && b.Choice != null)
                return SameChoiceReference(a, b);
            if (op == "=" && a.SharedEncodingPage is { } leftPage && b.SharedEncodingPage is { } rightPage)
                return _s.Compare("=", leftPage, rightPage);
            if (op == "=" && a.Option is { } first && b.Option is { } second)
                return _s.Or(_s.And(Smt.NullOf(a), Smt.NullOf(b)),
                    _s.And(_s.And(_s.NonZero(a), _s.NonZero(b)), _s.Compare("=", first.Id, second.Id)));
            if (a.Row != null || b.Row != null)
                throw new Unsupported(Proof.RowIdentity);
            if (a.Clo != null || b.Clo != null)
                throw new Unsupported("comparing closures by object identity");
            if (a.IsAsyncMarker || b.IsAsyncMarker)
                throw new Unsupported("comparing F# async builders or activations by object identity");
            if (op == "=" && ReferenceEquals(a, CachedCompletion) && ReferenceEquals(b, CachedCompletion))
                return Cond.True;
            if (a.Workflow != null || b.Workflow != null || a.Awaited != null || b.Awaited != null)
                throw new Unsupported("comparing tasks or F# async workflows by object identity");
            bool Collection(Val v) => v.Copy != null || v.Sequence != null || ExecutionRules.ReferenceCollection(v.Strings != null, v.List != null,
                v.Case != null || v.Choice != null, v.Table != null, v.Some != null, v.Items != null);
            if (Collection(a) || Collection(b))
                throw new Unsupported("comparing collection or option references");
            // Two strings with ids (literals get theirs): by id.
            if (a.Span is { ElemBytes: 2 } && b.Span is { ElemBytes: 2 } && StringIdOf(a) is { } sa && StringIdOf(b) is { } sb)
            {
                if (_transformIds.Count > 0)
                {
                    var transformed = ExpressionReach(_s.Defs.ToString(), _transformIds, includeAssertions: false);
                    if (transformed(sa.Smt) || transformed(sb.Smt))
                        throw new Unsupported("reference identity of a framework text result");
                }
                _stringIdentityTests++;
                return op switch
                {
                    "=" => _s.Compare("=", sa, sb),
                    "bvugt" or "bvult" => _s.Not(_s.Compare("=", sa, sb)),
                    _ => throw new Unsupported("comparing strings by " + op),
                };
            }
            if (MayBeSingleton(a, b) || MayBeSingleton(b, a))
                throw new Unsupported("comparing an object with one a static constructor made, which it may be");
            // (Two arrays: by id too.)
            if (SymbolicRules.CompareById(a.Obj != null, b.Obj != null, a.Ref != null, b.Ref != null,
                WholeArray(a) != null, WholeArray(b) != null))
            {
                // A reference that is one of several objects: by id. Of two
                // types no object can be both (classes neither derived from
                // the other, say), only when both are null.
                Val ia = ComparisonId(a) ?? throw new Unsupported("comparing an object reference with something else");
                Val ib = ComparisonId(b) ?? throw new Unsupported("comparing an object reference with something else");
                // An array and a reference typed otherwise (object, Array,
                // an interface; one of either, met at a join): the other's
                // id isn't one of arrays (an input's region, a field's value
                // free), so whether it is that array isn't modelled.
                string? RefKind(Val v) => WholeArray(v) is not null || v.Obj?.Type is "array" or "array span" ? "array"
                    : v.Obj is { Type: null } && ObjectRegions(v).Any(r => _regions[r].ArrayOf is not null) ? null : "object";
                if (!a.IsNullLiteral && !b.IsNullLiteral && RefKind(a) is var ka && RefKind(b) is var kb && (ka is null || kb is null || ka != kb))
                    throw new Unsupported($"comparing an array with a reference of type {DeclaredType(ka == "array" ? b : a) ?? "not known"}");
                CheckEmptyIdentity(ObjectRegions(a), ObjectRegions(b));
                if (_arraysApart && ObjectRegions(a).Any(ra => _inputArrays.Contains(ra) && ObjectRegions(b).Any(rb => rb != ra && _inputArrays.Contains(rb))))
                    throw new Unsupported("comparing two array arguments by reference, in a spec with more than 4 that may be one array: mark it [SeparateInputs] if callers never pass one twice");
                if (op != "=")
                    throw new Unsupported("comparing references by " + op);
                if (DeclaredType(a) is string ta && DeclaredType(b) is string tb && ta != tb && ta != "array" && tb != "array" && !Related(ta, tb) && !Related(tb, ta)
                    // (a union's holder is typed as the union: it is one of its cases)
                    && UnionCases(ta) is null && UnionCases(tb) is null)
                    return _s.And(_s.Compare("=", ia, Smt.Const(0, 32)), _s.Compare("=", ib, Smt.Const(0, 32)));
                return _s.Compare("=", ia, ib);
            }
            if (a.Ref is not null && b.Ref is not null)
            {
                // Two references: equal when both are null, or neither is and
                // they point at the same place. (cgt.un/clt.un against a null
                // one is `!=`.)
                int empty = EmptyRegion();
                Cond na = a.Ref.Mem == empty ? Cond.True : Smt.NullOf(a), nb = b.Ref.Mem == empty ? Cond.True : Smt.NullOf(b);
                // Into different memory: two objects are different addresses,
                // but other refs can be the same one (a span's end and the
                // next one's start).
                bool Object(RefV r) => r.Mem == empty || _regions[r.Mem].IsObject && r.Offset.K == 0;
                if (!SymbolicRules.ComparableLocations(a.Ref.Mem, b.Ref.Mem, Object(a.Ref), Object(b.Ref)))
                    throw new Unsupported("comparing refs into different memory (they can be the same address)");
                // Which of two fields comes first is the target's layout's
                // to say (a class's fields may be reordered), not this one's.
                if (SymbolicRules.LogicalOrdering(op == "=", a.Ref.Mem == b.Ref.Mem, _regions[a.Ref.Mem].Logical, na.K == true, nb.K == true))
                    throw new Unsupported("ordering refs into an object's or struct's fields");
                if (na.K == false && nb.K == false)
                    return a.Ref.Mem == b.Ref.Mem ? _s.Compare(op, a.Ref.Offset, b.Ref.Offset)
                        : op == "=" ? Cond.False : throw new Unsupported("comparing references by " + op);
                Cond same = a.Ref.Mem == b.Ref.Mem ? _s.Compare("=", a.Ref.Offset, b.Ref.Offset) : Cond.False;
                Cond equal = _s.Or(_s.And(na, nb), _s.And(_s.And(_s.Not(na), _s.Not(nb)), same));
                return op switch
                {
                    "=" => equal,
                    "bvugt" or "bvult" when na.K == true || nb.K == true => _s.Not(equal),
                    _ => throw new Unsupported("comparing references by " + op),
                };
            }
            // Arrays and spans are compared by reference only with null
            // (above); a reference that is one of two (Mixed) or one against
            // a number has no SMT to compare.
            if (!ExecutionRules.ScalarComparison(a.Span != null, b.Span != null, a.Ref != null, b.Ref != null,
                a.Smt == "mixed", b.Smt == "mixed"))
                throw new Unsupported("comparing an array, span or a reference that is one of two by " + op);
            (a, b) = Same(a, b);
            if (a.Number == NumberKind.Float) return FloatCompare(op, a, b);
            var comparison = _s.Compare(op, a, b);
            if (st.Trace != null && ExecutionRules.TraceComparison(comparison.K != null, op))
                Record(st, new(pc, op, Left: a, Right: b, Comparison: comparison));
            return comparison;
        }

        Val LoadSlot(bool isArg, int i)
        {
            if (edit?.Slot is { } replacement)
            {
                if (_compareMutation) CheckStringLoad(f, st, isArg, i, replacement);
                if (replacement.Index < 0) return NullLiteral;
                isArg = replacement.Argument;
                i = replacement.Index;
            }
            int region = (isArg ? f.ArgRegion : f.LocalRegion)[i];
            Slot slot = isArg ? argSlots[i] : locals[i];
            Val value = region < 0 ? (isArg ? st.Args[i] : Use(st.Locals[i]))
                : LoadScalar(st.Mem, new(region, Smt.Const(0, 64)), slot);
            // A copy of a live collector would share its mutable tail cell.
            if (slot.Kind == 'Y' && value.List?.Length.K != 0)
                throw new Unsupported("copying a live F# list collector");
            if (ReferenceEquals(value, ScratchToken)) throw new Unsupported("a scratch scope used as a value");
            if (value.CaughtType != null && st.Caught == null && !f.CatchResults)
                throw new Unsupported("an exception object used outside its handler");
            return f.NoOverflow ? TypedInteger(value, slot) : value;
        }

        void StoreSlot(bool isArg, int i, Val v)
        {
            Slot slot = isArg ? argSlots[i] : locals[i];
            if (!isArg && v.CaughtType != null && f.LocalRegion[i] < 0)
            {
                st.Locals[i] = v;
                return;
            }
            // String.Create passes one provider to the handler and itself.
            if (!isArg && ReferenceEquals(v, InvariantProvider) && f.LocalRegion[i] < 0 &&
                slot.Type is "System.IFormatProvider" or "System.Globalization.CultureInfo")
            {
                st.Locals[i] = v;
                return;
            }
            v = StoreTo(v, slot);
            if (st.Trace != null && slot is { Kind: 's', Type: null })
                Record(st, new(pc, isArg ? "Argument" : "Local", v, Index: i, Type: slot));
            int region = (isArg ? f.ArgRegion : f.LocalRegion)[i];
            if (region >= 0)
                st.Mem = StoreMem(st.Mem, region, Smt.Const(0, 64), v, slot.Bits / 8);
            else if (isArg)
                st.Args[i] = v;
            else
                st.Locals[i] = v;
        }

        Val AddressOf(bool isArg, int i)
        {
            Slot slot = isArg ? argSlots[i] : locals[i];
            if (!isArg && RegionLocal(f, st, i, slot)) return FrameAddress;
            // Its members are the only ones this can be passed to.
            if (slot.Kind == 'I' && !isArg) return st.Locals[i];
            if (slot.Kind is 'S' or 'V' or 'k' or 'Y' or 'H' || slot.Kind == 'l' && IsImmutableArray(slot.Type) ||
                slot.Kind is 't' or 'r' or 'l' && OneItemLiteral(f, r.Offset))
                return new("held value", 0, null, Held: new(isArg, i));
            int region = (isArg ? f.ArgRegion : f.LocalRegion)[i];
            if (region < 0)
                throw new Unsupported("the address of a " + (slot.Kind switch { 'r' => "ref or object", 't' => "string", _ => slot.Why ?? "local of this type" }));
            return new("ref", 0, null, Ref: new(region, Smt.Const(0, 64)));
        }

        RefV PopRef()
        {
            Val v = Pop(allowStackPointer: true);
            return v.Ref ?? throw new Unsupported("a load or store through something not a ref");
        }

        Slot TypeSlot(int token) => SlotOf(Subst(m.TypeName(MetadataTokens.EntityHandle(token)), f.TypeArgs));

        // A use of an array or object that throws when it is null: that
        // path fails; the rest go on knowing it isn't null. False when it is
        // always null.
        bool NotNull(Val v, string what)
        {
            Cond isNull = Smt.NullOf(v);
            if (v.Ref is { } at && at.Mem == EmptyRegion())
                isNull = Cond.True;
            if (isNull.K == false)
                return true;
            ExceptionCheck(st, _s.Not(isNull), "System.NullReferenceException", what + " of null", f, pc);
            st.Path = _s.And(st.Path, _s.Not(isNull));
            return isNull.K != true;
        }

        // A call's arguments, popped: room for `this` first when skip is 1.
        Val[] PopArgs(Callee callee, string[] methodArgs, int skip)
        {
            var cargs = new Val[skip + callee.Sig.ParameterTypes.Length];
            for (int i = cargs.Length - 1; i >= skip; i--)
            {
                try { cargs[i] = StoreTo(Pop(), CallSlot(Subst(callee.Sig.ParameterTypes[i - skip], methodArgs))); }
                catch (Unsupported ex)
                {
                    string hint = "";
                    if (callee.Def is { } target && target.M.IsFSharp &&
                        callee.Sig.ParameterTypes[i - skip].StartsWith("!!", StringComparison.Ordinal) &&
                        ParameterNames(target.M, target.M.R.GetMethodDefinition(target.H)).ElementAtOrDefault(i - skip) is { Length: > 0 } name)
                        hint = $". Consider a concrete type annotation for {name}";
                    throw new Unsupported($"{ex.Message} in argument {i - skip + 1} of {callee.Key} at {Where(method, pc)}{hint}");
                }
            }
            return cargs;
        }

        // Runs a callee (its body, or its contract block when it has one) and
        // joins its returns; false when every path through it fails.
        bool Invoke(Callee callee, Val[] cargs, string[] methodArgs, out Val? result, bool baseConstructor = false, bool directContinuation = false, bool trustedBoundary = false)
        {
            List<Return> crets;
            if (callee.Def is null) throw new Unsupported("unresolved method: " + callee.Key);
            if (world.Templates.Contains(callee.Def))
                throw new Unsupported($"a call to the contract template {Short(callee.Key)}");
            if (callee.Def.M.R.GetMethodDefinition(callee.Def.H).RelativeVirtualAddress != 0 && Contracts(callee.Def).Has)
                for (int p = 0; p < callee.Sig.ParameterTypes.Length; p++)
                    PassCollection(st, method, callee.Sig.ParameterTypes[p], cargs[ExecutionRules.ParameterIndex(p, callee.HasThis, cargs.Length)]);
            for (int p = 0; p < callee.Sig.ParameterTypes.Length; p++)
                if (RequiredValue(callee.Def, p + 1, callee.Sig.ParameterTypes[p]))
                    RequirePresentValues(st, cargs[ExecutionRules.ParameterIndex(p, callee.HasThis, cargs.Length)]);
            // Check even inlined helpers: a partial array violates the
            // signature even if this particular call never reads the hole.
            for (int p = 0; p < callee.Sig.ParameterTypes.Length; p++)
                if (NonNullRows(callee.Def, p + 1, callee.Sig.ParameterTypes[p], methodArgs))
                {
                    Val array = cargs[ExecutionRules.ParameterIndex(p, callee.HasThis, cargs.Length)];
                    Oblige(st, RowsPresent(st.Mem, array), $"passes {RowsName(callee.Sig.ParameterTypes[p])} with a null element to {Short(callee.Def.Key)}", method, pc);
                }
            List<Return> Initialize(MethodRef ctor)
            {
                // Run against the actual object, including a partially
                // initialized derived object at a base constructor call.
                var init = new Pass { Where = Where(method, pc), CheckInlineRequires = true,
                    CallSiteMethod = method, CallSitePc = pc };
                var initialized = Run(ctor, cargs, methodArgs, st.Path, st.Mem, init, checks: f.ChecksAt(pc));
                if (PreservedInvariant(ctor) is { } parent)
                    foreach (var ret in initialized)
                        RunInvariant(parent, cargs[0], ret.Path, ret.Mem,
                            $"breaks the invariant of {TypeShort(DeclaringType(ctor))}", init.Where, method, pc);
                return initialized;
            }
            if (world.HasScopedContracts && Stateful(callee.Def))
            {
                if (_deterministic)
                    throw new Unsupported("[Deterministic] cannot compare stateful models");
                ValidateTransition(callee);
                if (!world.SelectedWitness(callee.Def) || f.ChecksAt(pc) != BodyChecks.None)
                    throw new Unsupported("[StatefulModel] needs a selected model in an ordinary sequential proof");
                RequireSequentialCall(f);
                Relies.Add(callee.Def);
                RecordWitnessUse(callee.Def, st.Path);
                var transition = new Pass { ModelTransition = true, CheckInlineRequires = true,
                    ModelFault = callee.TrustedTask ? taskFault : null,
                    Where = Where(method, pc), CallSiteMethod = method, CallSitePc = pc };
                // A validated synchronous transition cannot throw. Its Requires
                // are proof obligations, even in a protected block.
                var enclosing = _catchSite;
                if (enclosing != null && (callee.TrustedTask || enclosing.Recover != null))
                    throw new Unsupported("unsupported protected stateful transition");
                _catchSite = null;
                try { crets = Run(callee.Def, cargs, methodArgs, st.Path, st.Mem, transition); }
                finally { _catchSite = enclosing; }
            }
            else if (baseConstructor)
                crets = Initialize(callee.Def);
            else if (callee.Def == _inlineMutationTarget
                || _compareMutation && MutationHelper(callee, _self) && !Recursive(callee.Def)
                    && Contracts(callee.Def) is { Has: true, GuardEnd: 0, BlockEnd: > 0 })
            {
                // Specs must see the edited target. Comparisons also need
                // concrete helper returns, since two independent results
                // satisfying a weak summary can differ for identical calls.
                // Both uses still check the callee's Requires.
                var inline = new Pass { Where = Where(method, pc), CheckInlineRequires = true };
                crets = Run(callee.Def, cargs, methodArgs, st.Path, st.Mem, inline, checks: f.ChecksAt(pc));
            }
            else if (trustedBoundary || Contracts(callee.Def) is { Has: true } summary
                && !(_catchSite != null && summary.GuardEnd > 0 && summary.GuardEnd == summary.BlockEnd
                    && PreservedInvariant(callee.Def) == null))
            {
                var clauses = Contracts(callee.Def);
                if (!trustedBoundary && _catchSite != null && (!callee.Def.M.HasAttribute(callee.Def.H, "NoThrowAttribute")
                    || clauses.GuardEnd != 0 || _catchSite.Recover != null))
                    throw new Unsupported("a summarized call inside a try block");
                // Its contract, not its body (that is proved on its own): the
                // block before (Requires), the memory it may change, the
                // block after (Ensures).
                // A closure (or a delegate on one) given to it: what it does to
                // the captured variables isn't followed (they are values here,
                // not memory a havoc would reach), so refused. The same
                // applies to values carried inside a pair.
                if (cargs.Any(a => a?.Smt == "pair"))
                    throw new Unsupported($"a pair passed to {Short(callee.Key)}, which has a contract");
                if (cargs.Any(a => a?.Clo is not null || a?.Del?.Target?.Clo is not null))
                    throw new Unsupported($"a lambda's captured variables passed to {Short(callee.Key)}, which has a contract");
                // A rejection spec has no normal result. Never let callers
                // assume postconditions that only hold vacuously.
                if (callee.Def.M.HasAttribute(callee.Def.H, "MustThrowAttribute"))
                {
                    Oblige(st, Cond.False, $"calls {Short(callee.Def.Key)}, whose contract requires a throw", method, pc);
                    result = null;
                    return false;
                }
                if (trustedBoundary)
                    RuntimeContract(f, st, pc, "trustedBoundary", "effects and declared contracts of " + callee.Key,
                        callee.Key, accepted: true);
                if (!trustedBoundary && f.NoAlloc && !callee.Def.M.HasAttribute(callee.Def.H, "NoAllocAttribute") &&
                    !AcceptedEffect(callee.Def, TrustFact.NoAlloc, f, st, pc))
                    Allocates(st, $"calls {Short(callee.Def.Key)}, whose contract doesn't say [NoAlloc]", f, pc);
                if (!trustedBoundary || callee.Def.M.HasAttribute(callee.Def.H, "ThrowsAttribute"))
                    CheckExceptionContract(callee.Def, st, f, pc);
                if (!trustedBoundary && f.NoOverflow && !callee.Def.M.HasAttribute(callee.Def.H, "NoOverflowAttribute")
                    && !(world.TrustedTarget(callee.Def.M, callee.Def.H) is { } target && AcceptedOverflow(target, f, st, pc)))
                    CheckBody(st, Cond.False, $"calls {Short(callee.Def.Key)}, whose contract doesn't say [NoOverflow]", f, pc);
                // A call to itself relies on its own Ensures: induction, so
                // it needs a measure that goes down (Decreases).
                if (Recursive(callee.Def))
                    Oblige(st, _measuredWhen, StepName(callee.Def) + ", with no Prove.Decreases to show the recursion ends", method, pc);
                // Its proof took `this` as never null; a `call` (not callvirt)
                // doesn't check, so this caller must.
                // Its proof took `this` as a whole object or struct of its
                // own; raw memory read as one (Unsafe.As over a span) may be
                // shorter or laid out otherwise, and its body isn't run here.
                if (callee.HasThis && cargs[0].Ref is { } thisAt && !_regions[thisAt.Mem].Logical)
                    throw new Unsupported($"a call to {Short(callee.Def.Key)} on raw memory, whose proof takes `this` as an object or struct of its own");
                if (callee.HasThis && cargs[0].Null is Cond thisNull && thisNull.K != false)
                    Oblige(st, _s.Not(thisNull), $"calls {Short(callee.Def.Key)} on null, whose proof takes `this` as never null", method, pc);
                List<(MethodRef Invariant, Val Arg)> argumentInvariants = [];
                CheckConstructionCall(st, cargs, callee.Def, method, pc);
                // Its proof took arguments declared non-null (F# types, C#'s
                // `T` without `?`) as never null: a caller must not pass null.
                for (int p = 0; p < callee.Sig.ParameterTypes.Length; p++)
                {
                    string pt = Subst(callee.Sig.ParameterTypes[p], methodArgs);
                    Val arg = cargs[ExecutionRules.ParameterIndex(p, callee.HasThis, cargs.Length)];
                    if (OpenName(pt) == ListType && TrySlotOf(pt) is { Kind: 'l' } listSlot)
                    {
                        var def = callee.Def;
                        var parameter = ListSlot(listSlot, def.M, def.M.Nullness(def.H, p + 1, argument: 1));
                        CheckListElements(st, arg, parameter, $"passes a list with a null element to {Short(def.Key)}", method, pc);
                    }
                    if (arg.Choice != null)
                        Oblige(st, ValidChoice(arg, callee.Def, p + 1), $"passes a null payload to {Short(callee.Def.Key)}", method, pc);
                    if ((arg.Some != null || arg.Case != null) && TrySlotOf(pt) is { Kind: 'p' or 'V' } union
                        && CaseParameter(callee.Def, p + 1, union)?.Cases is { } cases)
                    {
                        Oblige(st, ValidCase(arg, cases, st, method, pc), $"passes a null payload to {Short(callee.Def.Key)}", method, pc);
                        foreach (var (inv, payload) in CaseInvariants(arg, cases))
                        {
                            argumentInvariants.Add((inv, payload));
                            st.Path = RunInvariant(inv, payload, st.Path, st.Mem,
                                $"breaks the invariant of {TypeShort(DeclaringType(inv))} before passing it to {Short(callee.Def.Key)}",
                                Where(method, pc), method, pc);
                        }
                    }
                    if (arg.Choice != null || arg.Row != null || arg.Strings != null || arg.List != null || arg.Table != null || arg.Ref is not null || arg.Obj is not null || arg.Span is not null || arg.Smt == "mixed" || arg.IsNullLiteral)
                        if (DeclaredNonNull(callee.Def, p + 1, pt, callee.Sig.ParameterTypes[p]))
                            Oblige(st, _s.Not(Smt.NullOf(arg)), $"passes null to {Short(callee.Def.Key)}, whose proof takes {pt} as never null", method, pc);
                    // Its proof starts with each object's invariant, including
                    // when an argument is the caller's unfinished receiver.
                    if (!arg.IsNullLiteral && ArgumentInvariant(callee.Sig.ParameterTypes[p]) is { } argInvariant)
                    {
                        argumentInvariants.Add((argInvariant, arg));
                        st.Path = RunInvariant(argInvariant, arg, st.Path, st.Mem,
                            $"breaks the invariant of {TypeShort(pt)} before passing it to {Short(callee.Def.Key)}",
                            Where(method, pc), method, pc);
                    }
                }
                foreach (var arg in cargs)
                    CheckFieldInputs(st, arg, callee.Def, method, pc);
                // Proved for spans in separate memory: they must be.
                if (callee.Def.M.HasAttribute(callee.Def.H, "SeparateInputsAttribute"))
                {
                    if (cargs.Any(a => a.Smt == "mixed"))
                        throw new Unsupported($"a span passed to {Short(callee.Def.Key)} that is one of two");
                    // Its proof also took its spans as over none of the
                    // arrays its other arguments hold in fields: a span over
                    // an array, next to one that may hold arrays (an object,
                    // a ref, a struct with array fields), can't be shown to
                    // be. (The spec's own span inputs are over no
                    // field's array: it is refused or [SeparateInputs].)
                    // (A span input of the spec's may be over one too,
                    // unless it is refused or [SeparateInputs].)
                    if (cargs.Any(a => a.Span is { } sp && a.Smt != "array" && sp.Mem < _regions.Count
                            && (_regions[sp.Mem].ArrayOf is not null || _spansOverArrays && !_stringMem.Contains(sp.Mem)))
                        && (cargs.Any(a => a.Span is null && (a.Obj is not null || a.Ref is not null || a.Held is not null || a.Clo is not null || a.Del is not null))
                            // (A struct passed by value is its fields' bits.)
                            || callee.Sig.ParameterTypes.Any(t => HoldsObjects(Subst(t, methodArgs)))))
                        throw new Unsupported($"a span over an array passed to {Short(callee.Def.Key)}, which is [SeparateInputs], with an argument that may hold that array");
                    // Its array arguments it took as different arrays (empty
                    // ones too, which no memory check tells apart).
                    var arrays = cargs.Where(a => WholeArray(a) is not null || a.Obj?.Type == "array").ToList();
                    for (int i = 0; i < arrays.Count; i++)
                        for (int j = i + 1; j < arrays.Count; j++)
                        {
                            int[] ri = ObjectRegions(arrays[i]), rj = ObjectRegions(arrays[j]);
                            CheckEmptyIdentity(ri, rj);
                            if (_arraysApart && ri.Any(x => _inputArrays.Contains(x) && rj.Any(y => y != x && _inputArrays.Contains(y))))
                                throw new Unsupported($"two array arguments, that may be one array, passed to {Short(callee.Def.Key)}, which is [SeparateInputs]: mark the spec [SeparateInputs] too");
                            Val? ia = ObjectId(arrays[i]), ib = ObjectId(arrays[j]);
                            if (ia is null || ib is null)
                                throw new Unsupported($"an array passed to {Short(callee.Def.Key)}, which is [SeparateInputs], that can't be told from the others");
                            Oblige(st, _s.Or(_s.Compare("=", ia, Smt.Const(0, 32)), _s.Not(_s.Compare("=", ia, ib))),
                                $"passes {Short(callee.Def.Key)} one array twice", method, pc);
                        }
                    // (Strings aren't written: they may share.)
                    var spans = cargs.Select(a => a.Span).OfType<SpanV>().Where(sp => !_stringMem.Contains(sp.Mem)).ToList();
                    for (int i = 0; i < spans.Count; i++)
                        for (int j = i + 1; j < spans.Count; j++)
                            if (spans[i].Mem == spans[j].Mem)
                            {
                                Val End(SpanV sp) => _s.Binary("bvadd", sp.Start, _s.Binary("bvmul", _s.Resize(sp.Length, 64, false), Smt.Const((ulong)sp.ElemBytes, 64)));
                                Oblige(st, _s.Or(_s.Compare("bvule", End(spans[i]), spans[j].Start), _s.Compare("bvule", End(spans[j]), spans[i].Start)),
                                    $"passes {Short(callee.Def.Key)} spans that share memory", method, pc);
                            }
                }
                // Both paths owe the same call-site checks above. Keep the
                // summary when an argument invariant must also hold on exit.
                if (code == ILOpCode.Newobj && _catchSite == null && argumentInvariants.Count == 0 &&
                    FieldInitializer(callee.Def))
                    return JoinCall(callee, cargs, methodArgs, Initialize(callee.Def), directContinuation, out result);
                if (!trustedBoundary && UsesScopedContract(callee.Def))
                {
                    if (argumentInvariants.Count != 0 || !CanInlineSummary(callee, callee.Def))
                        throw new Unsupported("[AssumeContract] cannot follow a scoped call through " + callee.Key);
                    var inline = new Pass { Where = Where(method, pc), CheckInlineRequires = true };
                    crets = Run(callee.Def, cargs, methodArgs, st.Path, st.Mem, inline, checks: f.ChecksAt(pc),
                        trackPoints: f.TracksAt(pc));
                    return JoinCall(callee, cargs, methodArgs, crets, directContinuation, out result);
                }
                // Mutation comparisons already support local helpers
                // without executable guards. For guarded and referenced
                // helpers keep the ordinary retry's safety checks.
                if (!trustedBoundary && Retry is { } retry && argumentInvariants.Count == 0 &&
                    (_mutationTrial && MutationHelper(callee, _self) && !Recursive(callee.Def) &&
                        clauses is { GuardEnd: 0, BlockEnd: > 0 } || CanUseBody(callee)))
                {
                    if (!retry.Active.Add(callee.Def)) throw new Unsupported("recursive body retry");
                    try
                    {
                        retry.Used.Add(callee.Def);
                        var inline = new Pass { Where = Where(method, pc), CheckInlineRequires = true };
                        crets = Run(callee.Def, cargs, methodArgs, st.Path, st.Mem, inline, checks: f.ChecksAt(pc),
                            trackPoints: f.TracksAt(pc));
                    }
                    finally { retry.Active.Remove(callee.Def); }
                    return JoinCall(callee, cargs, methodArgs, crets, directContinuation, out result);
                }
                if (!trustedBoundary)
                {
                    Relies.Add(callee.Def);
                    RecordWitnessUse(callee.Def, st.Path);
                }
                string returns = Subst(callee.Sig.ReturnType, methodArgs);
                var site = Where(method, pc);
                // A trusted contract's placeholder body says nothing about its target.
                var allocated = ImmutableDictionary<int, string>.Empty;
                PublishedEffects? effects = null;
                var reference = trustedBoundary || TrustedContract(callee.Def) ? null : InferCallEffects(callee, returns, cargs, st.Mem, out allocated, out effects);
                var pass = new Pass { Where = site, CallSite = site, CallSiteMethod = method, CallSitePc = pc,
                    Result = reference ?? FreshResult(returns, cargs,
                        returns == callee.Sig.ReturnType ? ContractResultSlot(callee.Def, returns) : null) };
                if (TrustedContract(callee.Def) && OpaqueHelper(callee.Def))
                    SameResults(callee, world.TrustedTarget(callee.Def.M, callee.Def.H)!, cargs, pass.Result!, st, f);
                if (pass.Result is null && returns != "Void")
                    throw new Unsupported($"the result of {Short(callee.Def.Key)}, which has a contract, of type {returns}");
                // One that keeps its type's invariant: the object must hold it
                // when called (a constructor's is new), and holds it after.
                var invariant = PreservedInvariant(callee.Def);
                // A private one that may run on an object not finished
                // (RunsFinished: its constructors reach it) needs nothing
                // first; its proof shows it keeps the invariant if it held.
                bool unfinished = invariant != null && IsPrivate(callee.Def) && !RunsFinished(callee.Def);
                // (What it says is only taken, on this path: what fails in
                // the invariant method isn't this caller's.)
                Cond Holds(MethodRef inv, Cond on, ImmutableDictionary<int, string> mem)
                {
                    _quiet++;
                    try { return RunInvariant(inv, cargs[0], on, mem, null, pass.CallSite); }
                    finally { _quiet--; }
                }
                Cond heldBefore = unfinished && invariant != null ? Holds(invariant, st.Path, st.Mem) : Cond.True;
                Cond entry = st.Path;
                if (invariant != null && !unfinished && !IsCtor(callee.Def))
                    entry = RunInvariant(invariant, cargs[0], st.Path, st.Mem,
                        $"breaks the invariant of {TypeShort(DeclaringType(callee.Def))} before calling {Short(callee.Def.Key)}", pass.CallSite,
                        pass.CallSiteMethod, pass.CallSitePc);
                List<Return> ContractBlock(Cond on, ImmutableDictionary<int, string> memory)
                {
                    // A boundary without clauses never executes the body. Each
                    // invocation has its own unconstrained result.
                    if (trustedBoundary && clauses.BlockEnd == 0)
                        return [new(on, pass.Result, memory, st.Trace)];
                    return RunCallContract(callee.Def, cargs, methodArgs, on, memory, pass);
                }
                var before = ContractBlock(entry, st.Mem);
                if (before.Count == 0)
                {
                    result = null;
                    return false;
                }
                Cond path = before.Aggregate(Cond.False, (c, b) => _s.Or(c, b.Path));
                var mem0 = before.Skip(1).Aggregate(before[0].Mem, (mm, b) => MergeMem(b.Path, b.Mem, mm));
                if (ExecutionRules.CheckMeasure(Recursive(callee.Def), _measure != null, _quiet, pass.MeasuredWhen.K == true))
                    _obligations.Add(new(path, pass.MeasuredWhen, StepName(callee.Def) + " with no callee measure", pass.CallSite, method, pc));
                bool model = !trustedBoundary && TextModel(callee, cargs);
                var changed = AfterCall(callee.Def, cargs, pass, mem0, path, effects, trustedBoundary);
                if (allocated.Count != 0) changed = changed.SetItems(allocated);
                // RunSpec checks the same objects on both exits, except that
                // a failed constructor need not establish its own invariant.
                Cond PreservedOnExit(Cond on, ImmutableDictionary<int, string> mem, bool exceptional)
                {
                    if (invariant != null && !(exceptional && IsCtor(callee.Def)))
                        on = unfinished
                            ? _s.And(on, _s.Or(_s.Not(heldBefore), Holds(invariant, on, mem)))
                            : RunInvariant(invariant, cargs[0], on, mem, null, pass.CallSite);
                    if (changed != mem0)
                        foreach (var (inv, arg) in argumentInvariants)
                            on = RunInvariant(inv, arg, on, mem, null, pass.CallSite);
                    return on;
                }

                // A throw preserves applicable invariants without promising
                // a normal result or any of the callee's Ensures.
                if (CheckingThrows(f, pc) && callee.Def.M.HasAttribute(callee.Def.H, "ThrowsAttribute"))
                    _exceptionalExits.Add(new(PreservedOnExit(path, changed, exceptional: true), null, changed, st.Trace));
                // The block again, for its Ensures: what fails inside it is
                // the callee's to answer (its own proof checks the block), not
                // this caller's, so it isn't asked here.
                pass.After = true;
                _quiet++;
                try
                {
                    // A weak summary may admit results the implementation
                    // never returns. Confirm a suspected map failure using
                    // the actual helper after checking its Requires above.
                    if (!trustedBoundary && ReplayMapCall(method, pc))
                        crets = Run(callee.Def, cargs, methodArgs, path, mem0, new Pass { Where = pass.Where });
                    else
                    {
                        int start = _s.Quantifiers.Count;
                        crets = ContractBlock(path, changed);
                        for (int i = start; i < _s.Quantifiers.Count; i++)
                            _calleeQuantifiers.Add(_s.Quantifiers[i].Name);
                    }
                }
                finally { _quiet--; }
                if (model)
                {
                    if (!Recursive(callee.Def) && _quiet == 0 && !_unfolding && !KnownText(callee.Def, cargs[0]))
                    {
                        int heads = _loopValues.Count;
                        _unfolding = true;
                        var inline = new Pass { Where = site, CheckInlineRequires = true };
                        try { crets = Run(callee.Def, cargs, methodArgs, path, mem0, inline, checks: f.ChecksAt(pc)); }
                        finally { _unfolding = false; }
                        // A second loop execution would introduce independent
                        // induction variables. Keep each guarded result for
                        // later contracts. Straight-line code can be replayed
                        // without depending on a determinism comparison.
                        if (_loopValues.Count != heads && f.Pass?.After != true && !_secondCall)
                            foreach (var ret in crets) _textCalls.Add((callee.Def, cargs[0], ret));
                    }
                    else
                    {
                        if (_textCalls.Count == 0)
                            foreach (var read in _textReads) _s.NoteAccess(read);
                        _textSummaries.Add((pass.Result!.Smt, path));
                        crets = crets.Select(ret => RelateResults(callee.Def, cargs[0], ret)).ToList();
                    }
                }
                if (invariant != null || changed != mem0 && argumentInvariants.Count != 0)
                    crets = crets.Select(r => r with { Path = PreservedOnExit(r.Path, r.Mem, exceptional: false) }).ToList();
                // An object it returns, of a type with an invariant, holds it:
                // every object that exists does (a factory's caller learns
                // the invariant of what it made).
                // One declared non-null (an F# type, C#'s `T` without `?`)
                // isn't: its proof checked that.
                if (DeclaredNonNull(callee.Def, 0, returns, callee.Sig.ReturnType))
                    crets = crets.Select(r => r.Value?.Null is Cond n ? r with { Path = _s.And(r.Path, _s.Not(n)) } : r).ToList();
                if (pass.Result?.Obj is not null && InvariantOf(returns) is { } resultInvariant)
                    crets = crets.Select(r => r.Value is null ? r : r with { Path = RunInvariant(resultInvariant, r.Value, r.Path, r.Mem, null, pass.CallSite) }).ToList();
                if (_machine != null && TrustedContract(callee.Def))
                {
                    // Workflow totality ranges over every allowed result.
                    // Restrict only fresh results on paths admitted by Requires.
                    var allowed = crets.Aggregate(Cond.False, (c, ret) => _s.Or(c, ret.Path));
                    _s.Defs.Append($"(assert (=> {path.Smt} {allowed.Smt}))\n");
                }
                if (_mustThrow != null && CheckingThrows(f, pc) && callee.Def.M.HasAttribute(callee.Def.H, "NoThrowAttribute"))
                    ConstrainThrowSummary(st.Path, crets);
            }
            else if (TryLengthProof(callee, cargs, methodArgs, st, f, pc, out result))
                return true;
            else
            {
                if (callee.Def.M == world.Specs && callee.Sig.ReturnType != "Void"
                    && !IsGenerated(callee.Def) && !Contracts(callee.Def).Has)
                    _solver.Profile?.Inline(callee.Def);
                crets = Run(callee.Def, cargs, methodArgs, st.Path, st.Mem, checks: f.ChecksAt(pc), inline: true,
                    predicateDepth: PredicateDepth(f, pc), trackPoints: f.TracksAt(pc),
                    caller: f.Checks == BodyChecks.None && _purity == null ? null : new(f.Method, pc, f.Caller));
            }
            return JoinCall(callee, cargs, methodArgs, crets, directContinuation, out result);
        }

        bool JoinCall(Callee callee, Val[] cargs, string[] methodArgs, List<Return> crets,
            bool directContinuation, out Val? result)
        {
            result = null;
            if (crets.Count == 0)
                return false; // every path through it fails, and is reported
            // A returned location must travel with its path and memory.
            // Split collection results only when the next instruction
            // consumes the result directly, never inside a callback.
            if (crets.Count > 1 && crets.Any(ret => ret.Value is { } v && MergeLocation(v) != -1)
                && TrySlotOf(Subst(callee.Sig.ReturnType, methodArgs)) is { } returnSlot
                && (returnSlot is { Kind: 'S' or 'r', Type: null } or { Kind: 'c' } ||
                    directContinuation && returnSlot.Kind == 'D'))
            {
                foreach (var ret in crets)
                {
                    State next = st.Fork(r.Offset, ret.Path);
                    next.Mem = ret.Mem;
                    next.Stack.Add(StoreTo(ret.RequireValue(), returnSlot));
                    add(next);
                }
                return false;
            }
            // A static void helper can append a different sequence on each
            // branch. Carry each memory to the caller's next instruction.
            if (directContinuation && !callee.HasThis && callee.Sig.ReturnType == "Void" &&
                _listCases is { } partitions && crets.Count > 1 &&
                crets.Any(ret => partitions.Key(ret.Mem) != partitions.Key(crets[0].Mem)))
            {
                foreach (var ret in crets)
                {
                    State next = st.Fork(r.Offset, ret.Path);
                    next.Mem = ret.Mem;
                    add(next);
                }
                return false;
            }
            Cond reached = crets[0].Path;
            result = crets[0].Value;
            var mem = crets[0].Mem;
            for (int i = 1; i < crets.Count; i++)
            {
                var ret = crets[i];
                reached = _s.Or(reached, ret.Path);
                result = result is null || ret.Value is null ? ret.Value : MergeVal(ret.Path, ret.Value, result);
                mem = MergeMem(ret.Path, ret.Mem, mem);
            }
            st.Path = reached;
            st.Mem = mem;
            if (f.Root && _indices.Count == 0 && result != null && callee.Sig.ReturnType == "Char" &&
                callee.Sig.ParameterTypes is ["Char[]", "Int32", "Int32", "Int32"] &&
                cargs is [{ Span: { } text }, var start, var end, var position])
                _runObservation = new(text, MemoryVersion(mem, text.Mem), start, end, position, result);
            return true;
        }

        // An array's element: the index (int32, sign-extended, or native
        // int) is checked against its length, as .NET throws.
        RefV? Element(Val index, Val array, string does)
        {
            if (IsGridOrRow(array))
                throw new Unsupported("integer grids support only read-only row and cell access");
            if (!NotNull(array, $"{does} an element"))
                return null;
            if (array.Copy != null) throw new Unsupported("writing or taking the address of a list copy");
            SpanV a = array.Span ?? throw new Unsupported($"an element of something not an array");
            UseArray(st, a.Mem, method, pc);
            if (_indices.Count == 1 && index.Width == 32)
                _predicateIndices.Add(index.Smt);
            if (_indices.Count == 0 && index.Width == 32)
                _s.NoteAccess(index.Smt);
            ObserveRow(st, a, index);
            if (_sortedVersions.Count != 0 && _indices.Count == 0 && index.Width == 32 &&
                _sortedVersions.TryGetValue(MemoryVersion(st.Mem, a.Mem), out var order))
                SortedRead(order, index);
            Val i = _s.Resize(index, 64, true);
            Cond valid = _s.Compare("bvult", i, _s.Resize(a.Length, 64, false));
            ExceptionCheck(st, valid, "System.IndexOutOfRangeException", $"{does} an array out of range", f, pc);
            if (ArrayLayout(_regions[a.Mem].ArrayOf) != null || SharedOf(_regions[a.Mem].ArrayOf) != null)
            {
                // Instantiate a predicate about rows at the index whose
                // fields are being read, also when it is not a loop index.
                if (_indices.Count == 0 && index.Width == 32)
                    _s.ArrayIndices.Add(index.Smt);
                // No element is available to dereference after a failed access.
                st.Path = _s.And(st.Path, valid);
                if (st.Path.K == false) return null;
            }
            return new(a.Mem, _s.Binary("bvadd", a.Start, ScaledBytes(i, a.ElemBytes)));
        }

        switch (code)
        {
            case ILOpCode.Nop: case ILOpCode.Volatile: case ILOpCode.Tail: Next(); return;
            case ILOpCode.Constrained when FSharpToString(m, st, f, pc, ref r):
                Next(); return;
            case ILOpCode.Ldsfld when InCctorUnderProof(m, method)
                && UnionFile(m, _cctorOf) is { } trigger && pc == trigger.Load:
                // The value is immediately popped. Verify the file too.
                Relies.Add(trigger.File);
                r.ReadInt32();
                Push(Smt.Const(0, 32));
                Next(); return;
            case ILOpCode.Ldsfld when InCctorUnderProof(m, method) && PeekToken(r) is int ownToken
                && MetadataTokens.EntityHandle(ownToken).Kind == HandleKind.FieldDefinition
                && FieldName(m, ownToken) is var own && own.StartsWith(m.TypeName(_cctorOf) + "::", StringComparison.Ordinal):
            {
                r.ReadInt32();
                if (!_cctorStraight)
                    throw new Unsupported("a static constructor with branches that reads its own field " + own);
                // Another method may set it, one called on the way among them
                // (a call to a method with a contract runs only its contract).
                if (world.StoredStatics.Contains(own))
                    throw new Unsupported("static field " + own + ", which a method may set");
                var fd = m.R.GetFieldDefinition((FieldDefinitionHandle)MetadataTokens.EntityHandle(ownToken));
                // Nor may code of an assembly not read have set it.
                if ((fd.Attributes & FieldAttributes.InitOnly) == 0 && SettableOutside(m, fd))
                    throw new Unsupported("static field " + own + ", which another assembly may set");
                // Data the binary carries starts it, not zero.
                if ((fd.Attributes & FieldAttributes.HasFieldRVA) != 0)
                    throw new Unsupported("static field " + own + ", which has initial data");
                Slot slot = SlotOf(fd.DecodeSignature(new TypeText(m), null));
                if (st.CctorStores is null)
                    throw new Unsupported("a static constructor's field " + own + ", which paths that met set differently");
                Push(st.CctorStores.TryGetValue(own, out Val? stored) ? stored
                    : slot.Kind == 's' ? ZeroScalar(slot)
                    : slot.Kind == 'r' && slot.Type is not null ? NullLiteral
                    : throw new Unsupported("a static field that isn't a number"));
                Next(); return;
            }
            case ILOpCode.Ldsfld when PeekToken(r) is int emptyToken && FieldName(m, emptyToken) == "System.String::Empty":
                r.ReadInt32();
                Push(LiteralString(""));
                Next(); return;
            case ILOpCode.Ldsfld when PeekToken(r) is int immutable && FieldName(m, immutable) is var known && ImmutableEmpty(known):
                r.Offset += 4;
                Push(ImmutableEmptyValue(Subst(known[..^"::Empty".Length], f.TypeArgs), st)); Next(); return;
            case ILOpCode.Ldsfld:
            {
                int token = r.ReadInt32();
                if (InfiniteRegexTimeout(m, token))
                {
                    Push(Smt.Const(unchecked((ulong)System.Text.RegularExpressions.Regex.InfiniteMatchTimeout.Ticks), 64));
                    Next(); return;
                }
                if (EmptyGuid(m, token))
                {
                    Push(Smt.Const(0, 128));
                    Next(); return;
                }
                if (CachedDelegate(method, pc, token, ref r, out Val? predicate))
                {
                    // The initializer constructs a delegate on the first call.
                    if (Allocates(st, "new cached delegate", f, pc)) return;
                    Push(predicate);
                    Next(); return;
                }
                if ((TimeConstant(m, token, FieldName(m, token)) ?? DecimalConstant(FieldName(m, token))) is Val value)
                {
                    Push(value); Next(); return;
                }
                if (_purity != null && ReadMutableStatic(m, token) is Val current)
                {
                    Push(current); Next(); return;
                }
                Slot slot = StaticField(m, token, out string name, out var statics);
                if (statics.TryGetValue(name, out Val? known))
                    Push(slot.Kind == 's' ? _s.Resize(known, slot.StackWidth, slot.Signed) : known);
                else
                    Push(slot.Kind == 's' ? ZeroScalar(slot)
                        : slot.Kind == 'r' && slot.Type is not null ? NullLiteral
                        : throw new Unsupported("a static field that isn't a number"));
                Next(); return;
            }
            case ILOpCode.Stsfld when _purity != null &&
                !(InCctorUnderProof(m, method)
                  && MetadataTokens.EntityHandle(PeekToken(r)) is { Kind: HandleKind.FieldDefinition } field
                  && m.R.GetFieldDefinition((FieldDefinitionHandle)field).GetDeclaringType() == _cctorOf):
                CheckPurity(st, Cond.False, "writes static field " + FieldName(m, r.ReadInt32()), method, pc, f.Caller);
                return;
            case ILOpCode.Stsfld when InCctorUnderProof(m, method):
            {
                // The static constructor under proof setting a field: of its
                // own type, read back below.
                int storeToken = r.ReadInt32();
                // A reference to a field (of a type another assembly defines too).
                if (MetadataTokens.EntityHandle(storeToken).Kind != HandleKind.FieldDefinition)
                    throw new Unsupported("a static constructor that sets a field through a reference");
                string name = FieldName(m, storeToken);
                // F#'s file-initialization flag (static let): it makes the
                // file's code run, which is proved where it is.
                if (name.StartsWith("<StartupCode$", StringComparison.Ordinal) && name.EndsWith("::init@", StringComparison.Ordinal))
                {
                    Pop();
                    Next(); return;
                }
                if (!name.StartsWith(m.TypeName(_cctorOf) + "::", StringComparison.Ordinal)
                    && UnionFile(m, m.R.GetFieldDefinition((FieldDefinitionHandle)MetadataTokens.EntityHandle(storeToken)).GetDeclaringType())?.File != method)
                    throw new Unsupported("a static constructor that sets another type's field " + name);
                Val value = Pop();
                {
                    var sfd = m.R.GetFieldDefinition((FieldDefinitionHandle)MetadataTokens.EntityHandle(storeToken));
                    Slot fslot = SlotOf(sfd.DecodeSignature(new TypeText(m), null));
                    if (fslot.Kind == 's' && value.Ref is null && fslot.Bits < value.Width)
                        value = _s.Resize(_s.Resize(value, fslot.Bits, false), fslot.StackWidth, fslot.Signed);
                }
                if (st.CctorStores is not null)
                    st.CctorStores = st.CctorStores.SetItem(name, value);
                Next(); return;
            }
            case ILOpCode.Ldtoken:
            case ILOpCode.Ldsflda:
            {
                int token = r.ReadInt32();
                // Only a member of the empty array can use its address.
                if (code == ILOpCode.Ldsflda && FieldName(m, token) is var constant && ImmutableEmpty(constant))
                {
                    Push(ImmutableEmptyValue(Subst(constant[..^"::Empty".Length], f.TypeArgs), st));
                    Next(); return;
                }
                if (LiteralSpan(m, f, pc, token, code == ILOpCode.Ldsflda, ref r) is { } data)
                {
                    Push(data);
                    Next(); return;
                }
                if (code == ILOpCode.Ldtoken) throw new Unsupported("IL Ldtoken in " + Short(method.Key));
                Slot slot = StaticField(m, token, out string name, out var statics);
                if (slot.Kind != 's')
                    throw new Unsupported("the address of a static field that isn't a number");
                // Its memory starts as zero: not one the static constructor set.
                if (statics.ContainsKey(name))
                    throw new Unsupported("the address of static field " + name + ", which its static constructor sets");
                if (!_staticRegions.TryGetValue((m, token), out int region))
                {
                    _regions.Add(new(name, Smt.Const((ulong)slot.Bits / 8, 64), Logical: StructOf(slot) != null, Fields: IsStruct(slot) ? LayoutOf(slot.RequireType()) : null));
                    _staticRegions[(m, token)] = region = _regions.Count - 1;
                    _constantMem[region] = ZeroMem();
                }
                Push(new("ref", 0, null, Ref: new(region, Smt.Const(0, 64))));
                Next(); return;
            }
            case ILOpCode.Ldarg_0: case ILOpCode.Ldarg_1: case ILOpCode.Ldarg_2: case ILOpCode.Ldarg_3:
                Push(LoadSlot(true, op - (int)ILOpCode.Ldarg_0)); Next(); return;
            case ILOpCode.Ldarg_s: Push(LoadSlot(true, r.ReadByte())); Next(); return;
            case ILOpCode.Ldarg: Push(LoadSlot(true, r.ReadUInt16())); Next(); return;
            case ILOpCode.Starg_s: StoreSlot(true, r.ReadByte(), Pop()); Next(); return;
            case ILOpCode.Starg: StoreSlot(true, r.ReadUInt16(), Pop()); Next(); return;
            case >= ILOpCode.Ldloc_0 and <= ILOpCode.Ldloc_3:
            case ILOpCode.Ldloc_s: case ILOpCode.Ldloc:
                Push(LoadSlot(false, IlDecoder.ReadLocal(op, ref r))); Next(); return;
            case >= ILOpCode.Stloc_0 and <= ILOpCode.Stloc_3:
            case ILOpCode.Stloc_s: case ILOpCode.Stloc:
                if (m.IsFSharp && stack.Count >= 3 && ReferenceEquals(stack[^2], stack[^3]) &&
                    (stack[^2].Format != null || stack[^2].Strings is { Length: not null, Region: >= 0 }) &&
                    CaptureSpill(f, pc, stack, ref r)) { Next(); return; }
                StoreSlot(false, IlDecoder.ReadLocal(op, ref r), Pop()); Next(); return;
            case ILOpCode.Ldarga_s:
            {
                int arg = r.ReadByte();
                if (ReferenceEquals(st.Args[arg], ScratchToken)) r.Offset = ScratchDiscard(method, pc);
                else Push(AddressOf(true, arg));
                Next(); return;
            }
            case ILOpCode.Ldarga: Push(AddressOf(true, r.ReadUInt16())); Next(); return;
            case ILOpCode.Ldloca_s: case ILOpCode.Ldloca:
            {
                int local = IlDecoder.ReadLocal(op, ref r);
                if (locals[local].Kind == 't' && StringToString(f, r, out int end))
                {
                    var text = LoadSlot(false, local);
                    if (!NotNull(text, "calls ToString")) return;
                    Push(text);
                    r.Offset = end;
                }
                else Push(NoItems(f, local, ref r) ?? AddressOf(false, local));
                Next(); return;
            }
            case ILOpCode.Ldind_r4: Push(Load(st, PopRef(), ScalarSlot("Single"), f, pc)); Next(); return;
            case ILOpCode.Ldind_r8: Push(Load(st, PopRef(), ScalarSlot("Double"), f, pc)); Next(); return;
            case >= ILOpCode.Ldind_i1 and <= ILOpCode.Ldind_i:
                Push(Load(st, PopRef(), IntegerLoad(), f, pc, typed: IlRules.TypedLoad(op)));
                Next(); return;
            case ILOpCode.Stind_ref when StoreBufferItem(st, f, pc): Next(); return;
            case ILOpCode.Stind_r4: case ILOpCode.Stind_r8:
            case ILOpCode.Stind_i1: case ILOpCode.Stind_i2: case ILOpCode.Stind_i4: case ILOpCode.Stind_i8: case ILOpCode.Stind_i:
            {
                Val v = Pop();
                RefV at = PopRef();
                int bytes = IlRules.StoreBytes(op, nativeWidth, 0);
                Store(st, at, v, bytes, f, pc);
                Next(); return;
            }
            case ILOpCode.Ldobj: { Slot t = TypeSlot(r.ReadInt32()); Push(Load(st, PopRef(), t, f, pc)); Next(); return; }
            // Arrays: a region and a length, as spans are.
            case ILOpCode.Ldlen when IsGridOrRow(stack[^1]):
            {
                Val array = Pop();
                if (!NotNull(array, "reads the length")) return;
                Push(_s.Resize(GridLength(array), nativeWidth, false));
                Next(); return;
            }
            case ILOpCode.Ldelem when ReferenceEquals(stack[^2], _integerGrid?.Input):
            case ILOpCode.Ldelem_ref when ReferenceEquals(stack[^2], _integerGrid?.Input):
            case ILOpCode.Ldelem_i4 when stack[^2].GridRow != null:
            {
                if (code == ILOpCode.Ldelem && m.TypeName(MetadataTokens.EntityHandle(r.ReadInt32())) != "Int32[]")
                    throw new Unsupported("an unexpected grid row type");
                Val index = Pop(), array = Pop();
                if (!NotNull(array, "reads a grid cell")) return;
                Push(ReadGrid(st, f, pc, array, index));
                Next(); return;
            }
            case ILOpCode.Ldlen:
            {
                Val array = Pop();
                if (!NotNull(array, "reads the length"))
                    return;
                Val length = ReadArrayLength(st, array, f, pc);
                Push(_s.Resize(length, nativeWidth, false));
                Next(); return;
            }
            case ILOpCode.Ldelem when stack[^2].Strings != null:
            case ILOpCode.Ldelem_ref when stack[^2].Strings != null:
            case ILOpCode.Stelem_ref when stack[^3].Strings != null:
            case ILOpCode.Stelem when stack[^3].Strings != null:
            {
                if (code is ILOpCode.Ldelem or ILOpCode.Stelem && !FrameworkType(m, MetadataTokens.EntityHandle(r.ReadInt32()), "System.String"))
                    throw new Unsupported("a string array access with a different element type");
                Val? value = code is ILOpCode.Ldelem_ref or ILOpCode.Ldelem ? null : Pop();
                Val index = Pop(), array = Pop();
                if (!NotNull(array, value is null ? "reads an element" : "writes an element")) return;
                UseArray(st, array.Strings!.Region, method, pc);
                StringElement(st, f, pc, array, index, value);
                Next(); return;
            }
            case ILOpCode.Localloc:
                Push(StackSpan(m, f, st, pc, Pop(), ref r));
                Next(); return;
            case ILOpCode.Newarr:
            {
                if (Allocates(st, "new array", f, pc)) return;
                var element = MetadataTokens.EntityHandle(r.ReadInt32());
                if (StartInterpolation(m, element, st, method, pc)) { Next(); return; }
                Val array = NewArray(st, Subst(m.TypeName(element), f.TypeArgs), Pop(), method, pc,
                    listRows: ListArrayElement(m, element));
                InitializeArrayData(m, f, st, pc, element, array, ref r);
                Push(array);
                Next(); return;
            }
            case ILOpCode.Ldelem_i1: case ILOpCode.Ldelem_u1: case ILOpCode.Ldelem_i2: case ILOpCode.Ldelem_u2:
            case ILOpCode.Ldelem_i4: case ILOpCode.Ldelem_u4: case ILOpCode.Ldelem_i8: case ILOpCode.Ldelem_i:
            case ILOpCode.Ldelem_r4: case ILOpCode.Ldelem_r8:
            case ILOpCode.Ldelem: case ILOpCode.Ldelema: case ILOpCode.Ldelem_ref:
            {
                if (stack[^2].Copy is { } copy)
                {
                    if (code == ILOpCode.Ldelema) throw new Unsupported("taking the address of a list copy element");
                    string? item = code == ILOpCode.Ldelem
                        ? Subst(m.TypeName(MetadataTokens.EntityHandle(r.ReadInt32())), f.TypeArgs) : null;
                    Val index = Pop();
                    Pop();
                    ReadCopy(copy, index, code, item, st, f, pc);
                    if (st.Path.K != false) Next();
                    return;
                }
                Slot? e = code switch
                {
                    ILOpCode.Ldelem_ref => null,
                    ILOpCode.Ldelem_r4 => ScalarSlot("Single"), ILOpCode.Ldelem_r8 => ScalarSlot("Double"),
                    >= ILOpCode.Ldelem_i1 and <= ILOpCode.Ldelem_i => IntegerLoad(),
                    _ => TypeSlot(r.ReadInt32()),
                };
                RefV? at = Element(Pop(), Pop(), "reads");
                if (at is null)
                    return;
                if (IsListArray(at.Mem))
                {
                    if (code != ILOpCode.Ldelem_ref || f.OldSites?.Contains(pc) == true)
                        throw new Unsupported("an unsupported read from an array of lists");
                    Push(ListRow(st, at, f, pc));
                }
                else if (_regions[at.Mem].ArrayOf is string listType && IsFSharpList(listType))
                {
                    if (code == ILOpCode.Ldelema || e != null && e.Type != listType)
                        throw new Unsupported("a list array accessed by address or as another type");
                    var memory = f.OldSites?.Contains(pc) == true ? f.LambdaEntry ?? throw new Unsupported("missing entry memory") : st.Mem;
                    Push(ReadListField(LoadMem(memory, at, 8), SlotOf(listType), MemoryVersion(memory, at.Mem), at, "::item"));
                }
                else if (SharedOf(_regions[at.Mem].ArrayOf) is { } shared)
                {
                    if (code == ILOpCode.Ldelema || e != null && e.Type != shared.Type)
                        throw new Unsupported("a reference array accessed by address or as another type");
                    var memory = f.OldSites?.Contains(pc) == true ? f.LambdaEntry : st.Mem;
                    Push(ReadSharedElement(shared, memory ?? throw new Unsupported("missing entry memory"), at));
                }
                else if (ArrayLayout(_regions[at.Mem].ArrayOf) is { IsValueType: false } row)
                {
                    if (code == ILOpCode.Ldelema || e != null && e.Type != row.Type)
                        throw new Unsupported("a reference array accessed by address or as another type");
                    var memory = f.OldSites?.Contains(pc) == true ? f.LambdaEntry : st.Mem;
                    Push(ReadArrayItem(memory ?? throw new Unsupported("missing entry memory"), at, e));
                }
                else if (e is null)
                    throw new Unsupported("a reference read from a numeric array");
                else
                    Push(code == ILOpCode.Ldelema ? new("ref", 0, null, Ref: at) : Load(st, at, e, f, pc, typed: IlRules.TypedLoad(op)));
                Next(); return;
            }
            case ILOpCode.Stelem_i1: case ILOpCode.Stelem_i2: case ILOpCode.Stelem_i4: case ILOpCode.Stelem_i8:
            case ILOpCode.Stelem_r4: case ILOpCode.Stelem_r8:
            case ILOpCode.Stelem_i: case ILOpCode.Stelem: case ILOpCode.Stelem_ref:
            {
                // F# uses typed stelem for interface arrays. Require the
                // exact framework element before using the reference store.
                int token = code == ILOpCode.Stelem ? r.ReadInt32() : 0;
                if (code == ILOpCode.Stelem && stack[^3].Span is { } rows && IsListArray(rows.Mem) &&
                    ListArrayElement(m, MetadataTokens.EntityHandle(token)) &&
                    m.TypeName(MetadataTokens.EntityHandle(token)) == _regions[rows.Mem].ArrayOf)
                    code = ILOpCode.Stelem_ref;
                Slot? element = code == ILOpCode.Stelem ? TypeSlot(token) : null;
                int bytes = IlRules.StoreBytes(op, nativeWidth, element?.Bits ?? 0);
                Val v = Pop();
                RefV? at = Element(Pop(), Pop(), "writes");
                if (at is null)
                    return;
                if (IsListArray(at.Mem))
                {
                    if (code != ILOpCode.Stelem_ref)
                        throw new Unsupported("an unsupported write to an array of lists");
                    ListRow(st, at, f, pc, v);
                }
                else if (_regions[at.Mem].ArrayOf is string listType && IsFSharpList(listType))
                {
                    if (code != ILOpCode.Stelem_ref && element?.Type != listType)
                        throw new Unsupported("a list array written as another type");
                    Store(st, at, PackListField(v, SlotOf(listType)), 8, f, pc);
                }
                else if (SharedOf(_regions[at.Mem].ArrayOf) is { } shared)
                    StoreSharedElement(shared, st, at, v, f, pc);
                else if (ArrayLayout(_regions[at.Mem].ArrayOf) is { IsValueType: false } layout)
                    StoreRow(st, at, layout, v, f, pc);
                else
                    Store(st, at, v, bytes, f, pc, element);
                Next(); return;
            }
            case ILOpCode.Stobj:
            {
                int stored = r.ReadInt32();
                if (StoreBufferItem(st, f, pc))
                {
                    Next(); return;
                }
                Slot t = TypeSlot(stored);
                Val v = Pop();
                Store(st, PopRef(), v, t.Bits / 8, f, pc, t);
                Next(); return;
            }
            case ILOpCode.Initobj:
            {
                int token = r.ReadInt32();
                if (stack[^1].Ref is { Offset.K: 0 } buffer && _inlineBuffers.ContainsKey(buffer.Mem))
                {
                    Pop();
                    st.Mem = st.Mem.SetItem(buffer.Mem, ZeroMem());
                    Next(); return;
                }
                if (stack[^1].Held is HeldV held)
                {
                    // default(Span<T>) into a span local or argument.
                    Pop();
                    if (held.Either != null) throw new Unsupported("clearing an immutable array in one of several objects");
                    if (held.Field is var (place, sequence, _))
                    {
                        Store(st, place, Smt.Const(0, 64), 8, f, pc);
                        StoredListField(place, st.Mem[place.Mem], sequence, EmptySequence(FunctionalTypes(sequence.RequireType())[0]).List!);
                        Next(); return;
                    }
                    Slot spanSlot = held.IsArg ? argSlots[held.Index] : locals[held.Index];
                    StoreSlot(held.IsArg, held.Index, Zero(spanSlot));
                    Next(); return;
                }
                Slot t = TypeSlot(token);
                Store(st, PopRef(), Smt.Const(0, Math.Max(t.Bits, 8)), t.Bits / 8, f, pc, t);
                Next(); return;
            }
            case >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4:
            {
                int literal = code switch
                {
                    ILOpCode.Ldc_i4_s => r.ReadSByte(),
                    ILOpCode.Ldc_i4 => r.ReadInt32(),
                    _ => InstructionStream.ImplicitInt(op)
                };
                Push(Smt.Const(unchecked((uint)(edit?.Constant ?? literal)), 32)); Next(); return;
            }
            case ILOpCode.Ldc_r4: Push(FloatBits(r.ReadUInt32(), 32)); Next(); return;
            case ILOpCode.Ldc_r8: Push(FloatBits(r.ReadUInt64(), 64)); Next(); return;
            case ILOpCode.Ldc_i8: Push(Smt.Const((ulong)r.ReadInt64(), 64)); Next(); return;
            case ILOpCode.Ldstr:
            {
                int token = r.ReadInt32();
                if (!FSharpPrint(m, f, token, ref r))
                    Push(StringConstant(m, token));
                else if (_purity != null)
                {
                    CheckPurity(st, Cond.False, "writes to the console", method, pc, f.Caller);
                    return;
                }
                else if (Allocates(st, "new PrintfFormat", f, pc))
                    return;
                Next(); return;
            }
            case ILOpCode.Ldnull: Push(new Val("null", 0, null)); Next(); return;
            case ILOpCode.Ldftn:
            {
                var fn = world.Resolve(m, MetadataTokens.EntityHandle(r.ReadInt32()));
                if (fn.Def is null || fn.TypeArgs.Length > 0 || fn.MethodArgs.Length > 0)
                    throw new Unsupported("ldftn of " + Short(fn.Key));
                if (_tracksEffects && (Observed(fn) || world.SelectedWitness(fn.Def) || UsesScopedContract(fn.Def)))
                    throw new Unsupported("cannot track calls through a callback: " + fn.Key);
                Push(new Val("fn", 0, null, Del: new(null, fn.Def)));
                Next(); return;
            }
            case ILOpCode.Dup: Push(stack[^1]); Next(); return;
            case ILOpCode.Pop: Pop(); Next(); return;
            case ILOpCode.Sizeof:
            {
                var t = MetadataTokens.EntityHandle(r.ReadInt32());
                string n = t.Kind == HandleKind.TypeSpecification
                    ? m.R.GetTypeSpecification((TypeSpecificationHandle)t).DecodeSignature(new TypeText(m), null)
                    : m.TypeName(t);
                Push(Smt.Const((ulong)SizeOf(Subst(n, f.TypeArgs)), 32));
                Next(); return;
            }
            case >= ILOpCode.Add and <= ILOpCode.Xor:
            {
                int checks = InstructionSemantics.DivisionChecks(op);
                Push(Arith(InstructionSemantics.BinaryOperator(op), checks != 0, checks == 2));
                Next(); return;
            }
            case ILOpCode.Shl: case ILOpCode.Shr: case ILOpCode.Shr_un:
                Push(Shift(InstructionSemantics.ShiftOperator(op))); Next(); return;
            case ILOpCode.Neg:
            {
                Val a = Pop();
                Push(a.Number == NumberKind.Float ? FloatNegate(a)
                    : f.NoOverflow ? UncheckedArithmetic(st, f, pc, "bvsub", Smt.Const(0, a.Width), a, IntegerView.Signed, negate: true)
                    : _s.Binary("bvsub", Smt.Const(0, a.Width), a));
                Next(); return;
            }
            case ILOpCode.Not: { Val a = Pop(); Push(_s.Binary("bvxor", a, Smt.Const(ulong.MaxValue, a.Width))); Next(); return; }
            case ILOpCode.Add_ovf: case ILOpCode.Add_ovf_un: case ILOpCode.Sub_ovf: case ILOpCode.Sub_ovf_un:
            case ILOpCode.Mul_ovf: case ILOpCode.Mul_ovf_un:
            {
                Val b = Pop(), a = Pop();
                (a, b) = Same(a, b);
                bool signed = InstructionSemantics.CheckedSigned(op);
                string kind = InstructionSemantics.CheckedOperator(op);
                Push(CheckedArithmetic(kind, a, b, signed, st, f, pc)); Next(); return;
            }
            case ILOpCode.Conv_r4: Push(ToFloat(Pop(), 32)); Next(); return;
            case ILOpCode.Conv_r8: Push(ToFloat(Pop(), 64)); Next(); return;
            case ILOpCode.Conv_r_un:
            {
                // The compiler follows conv.r.un with the requested precision.
                var peek = r;
                Push(ToFloat(Pop(), ExecutionRules.UnsignedFloatWidth(peek.RemainingBytes > 0 ? peek.ReadByte() : -1), unsigned: true));
                Next(); return;
            }
            case >= ILOpCode.Conv_i1 and <= ILOpCode.Conv_i8:
            case ILOpCode.Conv_u4: case ILOpCode.Conv_u8:
            case ILOpCode.Conv_u1: case ILOpCode.Conv_u2:
            case ILOpCode.Conv_i: case ILOpCode.Conv_u:
            {
                int bits = IntegerConversions.TargetBits((int)code, nativeWidth);
                bool signed = IntegerConversions.SignedTarget((int)code);
                int stackWidth = IntegerConversions.StackBits((int)code, nativeWidth);
                Val v = Pop();
                // C# emits ldarga/ldloca followed by conv.u for &value.
                // A reference has no numeric bits for Narrow to extend.
                if (v.Ref is { } address)
                {
                    bool local = Array.IndexOf(f.ArgRegion, address.Mem) >= 0 ||
                        Array.IndexOf(f.LocalRegion, address.Mem) >= 0;
                    if (!ExecutionRules.KeepStackAddress(op, local, _regions[address.Mem].Logical, address.Offset.K == 0))
                        throw new Unsupported("converting a reference to an integer");
                    Push(v with { StackPointer = true });
                    Next(); return;
                }
                Val converted = v.Number == NumberKind.Float
                    ? FloatToInteger(v, bits, signed, stackWidth, st, f, pc, false)
                    : _s.Narrow(v, bits, signed, stackWidth);
                if (SymbolicRules.CheckTruncation(f.NoOverflow, v.Number == NumberKind.Float, bits, v.Width))
                    CheckNarrowing(st, f, pc, v, bits, signed);
                Push(f.NoOverflow ? converted with { View = OverflowMath.StackView(bits, stackWidth, signed) } : converted);
                Next(); return;
            }
            case >= ILOpCode.Conv_ovf_i1_un and <= ILOpCode.Conv_ovf_u_un:
            case >= ILOpCode.Conv_ovf_i1 and <= ILOpCode.Conv_ovf_u8:
            case ILOpCode.Conv_ovf_i: case ILOpCode.Conv_ovf_u:
            {
                // The source and target must denote the same mathematical integer.
                bool fromSigned = !IntegerConversions.CheckedUnsignedSource((int)code);
                bool toSigned = IntegerConversions.SignedTarget((int)code);
                int bits = IntegerConversions.TargetBits((int)code, nativeWidth);
                int stackWidth = IntegerConversions.StackBits((int)code, nativeWidth);
                Val v = Pop();
                if (v.Number == NumberKind.Float)
                {
                    Push(FloatToInteger(v, bits, toSigned, stackWidth, st, f, pc, true));
                    Next(); return;
                }
                Push(CheckedInteger(v, fromSigned, toSigned, bits, stackWidth, st, f, pc));
                Next(); return;
            }
            case >= ILOpCode.Ceq and <= ILOpCode.Clt_un:
            {
                var comparison = Cmp(edit?.Test ?? InstructionSemantics.ComparisonOperator(op));
                Push(_s.FromCond(edit?.Negate == true ? _s.Not(comparison) : comparison)); Next(); return;
            }
            case ILOpCode.Endfinally:
            {
                if (st.Cleanup is not { } exit || pc < exit.Start || pc >= exit.End || st.Stack.Count != 0)
                    throw new Unsupported("a finally block without a pending exit");
                st.Cleanup = exit.Parent;
                if (exit.Exception is string exception)
                    ExceptionCheck(st, Cond.False, exception, "throws " + exception, f, pc, createsException: false);
                else
                {
                    ResumeLeave(f, st, pc, exit.Target);
                    add(st);
                }
                return;
            }
            case ILOpCode.Leave_s: case ILOpCode.Leave:
                if (f.Regions.IsDefaultOrEmpty && f.ItemLoops.Count == 0) throw new Unsupported("leave outside a try block");
                ResumeLeave(f, st, pc, Target(code == ILOpCode.Leave_s));
                st.Stack.Clear();
                add(st);
                return;
            case ILOpCode.Br_s: case ILOpCode.Br:
                int jumpPc = Target(InstructionSemantics.ShortBranch(op));
                if (jumpPc == 0 && f.Pass is { BlockOnly: false } && _tailJumps.Contains((method, pc)))
                {
                    if (stack.Count != 0) throw new Unsupported("a tail jump with a nonempty stack");
                    if (Invoke(world.Resolve(m, method.H), st.Args, f.TypeArgs, out Val? tailResult))
                        rets.Add(new(st.Path, tailResult, st.Mem));
                    return;
                }
                st.Pc = jumpPc;
                add(st);
                return;
            case >= ILOpCode.Brfalse_s and <= ILOpCode.Blt_un_s:
            case >= ILOpCode.Brfalse and <= ILOpCode.Blt_un:
            {
                string test = edit?.Test ?? BlockRules.BranchTest(op);
                Cond condition = test.Length == 0 ? _s.NonZero(Pop()) : Cmp(test);
                if (InstructionSemantics.NegatesTest(op) ^ (edit?.Negate == true)) condition = _s.Not(condition);
                if (edit?.Branch is bool take) condition = take ? Cond.True : Cond.False;
                Branch(condition, Target(InstructionSemantics.ShortBranch(op)));
                return;
            }
            case ILOpCode.Switch:
            {
                Val v = Pop();
                int count = IlDecoder.ReadSwitch(ref r, out int fall);
                var targets = new int[count];
                for (int i = 0; i < count; i++) targets[i] = r.ReadInt32();
                Cond rest = st.Path;
                for (int i = 0; i < count; i++)
                {
                    Cond c = _s.Compare("=", v, Smt.Const((ulong)i, v.Width));
                    int destination = edit?.SwitchEdit is { } arm && arm.Index == i
                        ? arm.Target : InstructionStream.Target(fall, targets[i], r.Length);
                    var taken = _s.And(rest, c);
                    VisitEdge(f, pc, destination, taken);
                    add(st.Fork(destination, taken));
                    rest = _s.And(rest, _s.Not(c));
                }
                st.Pc = edit?.SwitchEdit is { Index: -1 } other ? other.Target : fall;
                st.Path = rest;
                VisitEdge(f, pc, st.Pc, rest);
                add(st);
                return;
            }
            case ILOpCode.Ret:
            {
                Val? result = stack.Count > 0 ? Pop() : null;
                if (edit?.ZeroReturn == true && result != null)
                    result = Smt.Const(0, result.Width);
                // The frame's own locals and arguments end here: a ref or
                // span into them would dangle in the caller.
                int into = result?.Ref?.Mem ?? result?.Span?.Mem ?? -1;
                if (into >= 0 && (Array.IndexOf(f.ArgRegion, into) >= 0 || Array.IndexOf(f.LocalRegion, into) >= 0))
                    throw new Unsupported("returning a ref into its own local or argument");
                if (st.Trace != null && result != null)
                    Record(st, new(pc, "Return", result, Type: _returnType));
                rets.Add(new(st.Path, result, st.Mem, st.Trace) { Zero = st.Zero, ReturnPc = pc });
                return;
            }
            case ILOpCode.Rethrow:
                if (st.Caught is not { } caught) throw new Unsupported("rethrow outside a catch handler");
                ExceptionCheck(st, Cond.False, caught.Type, "rethrows " + caught.Type, f, pc, createsException: false);
                return;
            case ILOpCode.Throw:
                if (st.Stack[^1].CaughtType is { Length: > 0 } thrown)
                    ExceptionCheck(st, Cond.False, thrown, "throws " + thrown, f, pc, createsException: false);
                else if (TracksExceptions(f, pc) && st.Stack[^1].IsNullLiteral)
                    ExceptionCheck(st, Cond.False, "System.NullReferenceException", "throws null", f, pc);
                else if (method == _equivalentTo || !OldStyleRequires(f, pc))
                    Oblige(st, Cond.False, "throws", method, pc);
                else if (f.Root && _interfaceEntries.Count != 0)
                    Oblige(st, _s.Not(_interfaceDomain), "throws on an allowed interface input", method, pc);
                else
                    TrustGuard(st, f);
                return;
            case ILOpCode.Newobj:
            {
                if (PruneCalls && HasSymbolicAssumption && !CallFeasible(st.Path)) return;
                var callee = world.Resolve(m, MetadataTokens.EntityHandle(r.ReadInt32()));
                if (SegmentMember(callee, st, f, pc, construct: true))
                {
                    if (st.Path.K != false) Next();
                    return;
                }
                if (FinishInterpolation(m, callee, st, f, pc, ref r)) { Next(); return; }
                if (callee.Key == NullableCtor && callee.TypeArgs is [var underlying])
                {
                    Push(NewNullable(callee, Subst(underlying, f.TypeArgs), Pop()));
                    Next(); return;
                }
                if (callee.Key == TokenCtor && CancellationMember(callee))
                {
                    Push(FixedToken(_s.NonZero(Pop())));
                    Next(); return;
                }
                if (callee.Key is "System.String::.ctor(Char[])Void" or "System.String::.ctor(Char[],Int32,Int32)Void"
                    && (!UsesZeroCore() || ZeroCharConstructor(callee)))
                {
                    RequireFrameworkMember(callee);
                    Val? length = callee.Sig.ParameterTypes.Length == 3 ? Pop() : null;
                    Val? start = length == null ? null : Pop();
                    Push(StringFromChars(Pop(), start, length, st, f, pc));
                    Next(); return;
                }
                if (f.NoAlloc && AllocatingConstructor(callee)
                    && Allocates(st, "new " + callee.Key[..callee.Key.IndexOf("::", StringComparison.Ordinal)], f, pc))
                    return;
                if (callee.Key == CellType + "::.ctor(!0)Void" && FSharpMember(callee) && callee.TypeArgs is [var item])
                {
                    Push(NewCell(st, Subst(item, f.TypeArgs), Pop(), f, pc));
                    Next(); return;
                }
                if (callee.Key == "System.ValueTuple`2::.ctor(!0,!1)Void" && callee.TypeArgs is ["String", "Int32"])
                {
                    RequireFrameworkMember(callee);
                    Val second = Pop(), first = Pop();
                    Push(new Val("value pair", 0, null) { Items = TupleItems([first, second]) });
                    Next(); return;
                }
                if (NewOrdinalValue(callee, st) || NewOpaqueField(callee, st, f, r) || NewQueue(callee, st, f, pc)
                    || TableConstructor(callee, st, f, pc))
                {
                    Next(); return;
                }
                if (callee.Key.StartsWith("System.", StringComparison.Ordinal) && ModelledTime(callee))
                {
                    RequireFrameworkMember(callee);
                    var parts = new Val[callee.Sig.ParameterTypes.Length];
                    for (int i = parts.Length - 1; i >= 0; i--) parts[i] = Pop();
                    Push(TimeResult(callee.Key, parts, st, f, pc)); Next(); return;
                }
                if (callee.Key.StartsWith("System.Decimal::.ctor(", StringComparison.Ordinal))
                {
                    Push(DecimalConstructor(callee, st, f, pc)); Next(); return;
                }
                string key = callee.Key;
                // An exception thrown at once: that path fails whatever its
                // constructor does, so it isn't run.
                var peek = r;
                if (key.Contains("Exception::.ctor") && peek.RemainingBytes > 0 && peek.ReadByte() == (byte)ILOpCode.Throw)
                {
                    if (_transitions.Contains(method))
                    {
                        // The standalone check validates the transition itself.
                        // At a call, keep its writes even on the exceptional exit.
                        if (f.Pass?.ModelTransition == true)
                        {
                            var fault = f.Pass.ModelFault ?? throw new Unsupported("await the failing model directly");
                            fault(st, key[..key.IndexOf("::", StringComparison.Ordinal)]);
                        }
                        else if (!f.Root) throw new Unsupported("unexpected stateful model invocation");
                        return;
                    }
                    if (TracksExceptions(f, pc))
                    {
                        string thrownType = key[..key.IndexOf("::", StringComparison.Ordinal)];
                        bool cancellation = thrownType is OperationCanceled or TaskCanceled;
                        if (!cancellation || !CancellationMember(callee)) RequireFrameworkMember(callee);
                        if (!SupportedException(thrownType)
                            || callee.Sig.ParameterTypes.Any(t => t != "String" && !(cancellation && t == TokenType)))
                            throw new Unsupported(ExceptionMarker + " cannot model " + key);
                        ExceptionCheck(st, Cond.False, thrownType, "throws", f, pc, createsException: false);
                        return;
                    }
                    int argc = callee.Sig.ParameterTypes.Length;
                    for (int i = 0; i < argc; i++) Pop();
                    Push(new Val("exception", 0, null));
                    Next(); return;
                }
                // A delegate: what ldftn gave, on its target (a lambda's closure).
                if (IsDelegateCtor(key))
                {
                    Val fn = Pop(), target = Pop();
                    if (fn.Del is null)
                        throw new Unsupported("a delegate of a method pointer not from ldftn");
                    // A closed instance delegate needs its receiver even if
                    // the caller never invokes it (e.g. All on an empty array).
                    MethodRef fnMethod = fn.Del.Fn;
                    if ((fnMethod.M.R.GetMethodDefinition(fnMethod.H).Attributes & MethodAttributes.Static) == 0
                        && !NotNull(target, "creates a delegate for an instance method"))
                        return;
                    Push(new Val("delegate", 0, null, Del: new(target.IsNullLiteral ? null : target, fnMethod)));
                    Next(); return;
                }
                if (callee.Def is not null && ClosureModelled(DeclaringType(callee.Def)))
                {
                    // C#'s is filled field by field after; F#'s constructor
                    // takes the values: run it on the closure.
                    var closure = new Val("closure", 0, null, Clo: new(DeclaringType(callee.Def), _indices.Count));
                    if (world.ZeroPromotionOom && !m.IsFSharp && callee.Sig.ParameterTypes.Length == 0 && UsesZeroCore())
                        closure.Clo!.UnusedIn = f;
                    if (callee.Sig.ParameterTypes.Length > 0)
                    {
                        var fargs = PopArgs(callee, [], 1);
                        fargs[0] = closure;
                        if (!Invoke(callee, fargs, [], out _))
                            return;
                    }
                    Push(closure);
                    Next(); return;
                }
                if (_concurrent != null && key == "System.Object::.ctor()Void")
                {
                    Push(NewMonitorObject(callee, st));
                    Next(); return;
                }
                if (key == OneItemSpan && callee.TypeArgs is [var single])
                {
                    Push(OneItem(callee, Subst(single, f.TypeArgs), st, f, pc));
                    Next(); return;
                }
                // An empty list of numbers, strings, records or objects.
                if (key.StartsWith("System.Collections.Generic.List`1::.ctor(", StringComparison.Ordinal) && callee.TypeArgs is [var held])
                    NeedSharedList(Subst(held, f.TypeArgs));
                if (key.StartsWith("System.Collections.Generic.List`1::.ctor(", StringComparison.Ordinal) && callee.TypeArgs.Length == 1
                    && BuilderElement(Subst(callee.TypeArgs[0], f.TypeArgs)) is string listElement && callee.Sig.ParameterTypes is [] or ["Int32"])
                {
                    RequireFrameworkMember(callee);
                    Val? cap = callee.Sig.ParameterTypes.Length == 1 ? Pop() : null;
                    Push(NewList(st, listElement, cap, f, pc));
                    Next(); return;
                }
                // A span of an array, or of a range of it.
                if ((key.StartsWith("System.Span`1::.ctor(", StringComparison.Ordinal) || key.StartsWith("System.ReadOnlySpan`1::.ctor(", StringComparison.Ordinal))
                    && callee.TypeArgs.Length == 1 && callee.Sig.ParameterTypes is [var p0, ..] && p0.EndsWith("[]", StringComparison.Ordinal)
                    && callee.Sig.ParameterTypes.Length is 1 or 3)
                {
                    RequireFrameworkMember(callee);
                    var sa = new Val[callee.Sig.ParameterTypes.Length];
                    for (int i = sa.Length - 1; i >= 0; i--) sa[i] = Pop();
                    Push(SpanOfArray(st, sa[0], sa.Length == 3 ? sa[1] : null, sa.Length == 3 ? sa[2] : null, SpanItemBytes(Subst(callee.TypeArgs[0], f.TypeArgs)), f, pc));
                    Next(); return;
                }
                if (NewStructTuple(callee, callee.TypeArgs.Select(t => Subst(t, f.TypeArgs)).ToArray(), () => Pop(), st, f, pc, out var tuple))
                {
                    Push(tuple);
                    Next(); return;
                }
                if (callee.Def is null)
                    throw new Unsupported("new " + Short(key));
                // A new object (or struct) in memory of its own, zero, made
                // by running its constructor on it.
                string type = key[..key.IndexOf("::", StringComparison.Ordinal)];
                var recordArgs = OwnerArguments(f, callee.TypeArgs.Select(t => Subst(t, f.TypeArgs)).ToArray());
                if (recordArgs.Length > 0)
                {
                    type += "<" + string.Join(",", recordArgs) + ">";
                    if (!ClosedFSharpClass(type)) throw new Unsupported("new " + Short(key));
                    var ctor = callee.Def;
                    callee = callee with { Sig = ctor.M.R.GetMethodDefinition(ctor.H).DecodeSignature(new TypeText(ctor.M), recordArgs) };
                }
                if (_mapping > 0 && MappedCase(callee, type, () => Pop(), out var mappedCase))
                {
                    Push(mappedCase);
                    Next(); return;
                }
                // Workflow states need the same heap identity on construction and input.
                if (_machine == null && NewListRecord(callee, type, () => PopArgs(callee, [], 1), st, f, pc, out var record))
                {
                    Push(record);
                    Next(); return;
                }
                Layout l = LayoutOf(type);
                var cargs = PopArgs(callee, [], 1);
                if (SharedOf(type) is { } shared)
                {
                    Val made = NewSharedObject(shared, st);
                    cargs[0] = made;
                    if (!Invoke(callee, cargs, recordArgs, out _)) return;
                    Push(made);
                    Next(); return;
                }
                _regions.Add(new($"new {type} at {Where(method, pc)}", Smt.Const((ulong)l.Size, 64), IsObject: !l.IsValueType, Logical: true, Fields: l, Exact: true));
                int region = _regions.Count - 1;
                st.Mem = st.Mem.SetItem(region, ZeroMem());
                cargs[0] = new("object", 0, null, Ref: new(region, Smt.Const(0, 64)));
                if (!Invoke(callee, cargs, recordArgs, out _))
                    return;
                if (!l.IsValueType && NewObjectNeedsCheck(callee.Def, out var newInvariant))
                    st.Path = RunInvariant(newInvariant, cargs[0], st.Path, st.Mem,
                        $"new {TypeShort(type)} breaks its invariant", Where(method, pc));
                Push(l.IsValueType ? LoadMem(st.Mem, new(region, Smt.Const(0, 64)), l.Size) : cargs[0]);
                Next(); return;
            }
            case ILOpCode.Call or ILOpCode.Callvirt:
            {
                if (PruneCalls && HasSymbolicAssumption && !CallFeasible(st.Path)) return;
                var target = MetadataTokens.EntityHandle(r.ReadInt32());
                var callee = world.Resolve(m, target);
                if (code == ILOpCode.Call && callee.Key == FrameMarker)
                {
                    callee = FrameTransition(m, callee, stack);
                    target = callee.RequireDefinition().H;
                }
                CheckContractName(callee, method, pc);
                RecordCall(st, f, callee);
                if (Configured(callee))
                {
                    Respond(callee, st, f, r.Offset, add, taskFault);
                    return;
                }
                if (FluentMarker(callee, target, st, f))
                {
                    Next();
                    return;
                }
                // Explicit witnesses and deterministic models retain their
                // semantics. Otherwise use only the dependency's contract.
                if (callee.Def is { } dependency && world.Trust.Accepts(dependency, TrustFact.All)
                    && !TrustedContract(dependency) && !OpaqueHelper(dependency) && !_opaqueTargets.Contains(dependency)
                    && !PolicyOpaque(callee, dependency))
                {
                    if (_tracksEffects && UsesScopedContract(dependency))
                        throw new Unsupported("cannot track calls through a trust boundary: " + dependency.Key);
                    if (callee.TypeArgs.Length != 0 || callee.MethodArgs.Length != 0 || IsCtor(dependency)
                        || world.InterfaceSlots.ContainsKey(dependency) || callee.Sig.ParameterTypes.Any(t => t.EndsWith('&'))
                        || callee.Sig.ReturnType.EndsWith('&'))
                        throw new Unsupported("unsupported trust boundary for " + callee.Key);
                    var inputs = PopArgs(callee, [], callee.HasThis ? 1 : 0);
                    if (callee.HasThis)
                    {
                        inputs[0] = Pop();
                        if (!NotNull(inputs[0], "calls " + Short(callee.Key))) return;
                    }
                    if (!Invoke(callee, inputs, [], out var unknown, trustedBoundary: true)) return;
                    if (callee.Sig.ReturnType != "Void")
                    {
                        Slot slot = CallSlot(callee.Sig.ReturnType);
                        Val value = StoreTo(unknown ?? throw new Unsupported("missing result for " + callee.Key), slot);
                        Push(f.NoOverflow ? TypedInteger(value, slot) : value);
                    }
                    Next(); return;
                }
                if (code == ILOpCode.Call && ReadChainCopy(callee, f, r) is { } copy)
                {
                    var source = Pop();
                    if (!NotNull(source, "reads the length")) return;
                    var snapshot = CopyChain(copy, source, st, f, pc);
                    if (copy.Reader.HasThis)
                    {
                        var receiver = Pop();
                        if (Smt.NullOf(receiver).K != false || receiver.Ref is not { } at || at.Mem == EmptyRegion())
                            throw new Unsupported("a possibly null chain reader");
                    }
                    Push(snapshot);
                    r.Offset = copy.End;
                    if (copy.Continuation is not int consumer) { Next(); return; }
                    target = MetadataTokens.EntityHandle(consumer);
                    callee = world.Resolve(m, target);
                    CheckContractName(callee, method, pc);
                }
                if (SegmentMember(callee, st, f, pc, construct: false) ||
                    FrameworkStringResult(m, target, callee, st, f, pc))
                {
                    if (st.Path.K != false) Next();
                    return;
                }
                if (InvariantNumber(m, callee, st, f, pc, ref r)) { Next(); return; }
                if (callee.TrustedInstance &&
                    !NotNull(stack[^callee.Sig.ParameterTypes.Length], "calls " + Short(callee.Key))) return;
                if (CollectionWrite(callee, st, f, pc, NotNull, r) || OpaqueCollectionCall(callee, st, f, pc, NotNull))
                {
                    if (st.Path.K == false) return;
                    Next(); return;
                }
                if (callee.TrustedTask && taskFault == null)
                    r.Offset = ReadTaskResult(f, r.Offset, callee.Sig.ReturnType, callee.TrustedValueTask);
                if (callee.Key == Utf8Getter && InlineFingerprint(f, pc, out var helper, out var input, out int end))
                {
                    if (!Feasible(st.Path)) return;
                    var text = input.Argument >= 0 ? LoadSlot(true, input.Argument) : LoadSlot(false, input.Local);
                    Push(OpaqueResult(world.Resolve(helper.M, helper.H), [text], st, f));
                    r.Offset = end;
                    Next(); return;
                }
                // CoreLib can compile Size to a literal for its own architecture.
                // It must agree with sizeof(nint) at the width being checked.
                if (code == ILOpCode.Call && !callee.HasThis && world.FrameworkCoreVersion != null &&
                    callee.Key is "System.IntPtr::get_Size()Int32" or "System.UIntPtr::get_Size()Int32")
                {
                    RequireFrameworkMember(callee);
                    Push(Smt.Const((ulong)(nativeWidth / 8), 32));
                    Next(); return;
                }
                if (callee.Key == "System.Environment::get_NewLine()String" && !callee.HasThis &&
                    world.FrameworkCoreVersion != null && callee.Def is { } newline &&
                    newline.M == world.Types.GetValueOrDefault("System.Object")?.M &&
                    ConstantLoad(newline) is { Code: ILOpCode.Ldstr } literal)
                {
                    RequireFrameworkMember(callee);
                    Push(LiteralString(newline.M.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(literal.Operand)))));
                    Next(); return;
                }
                if (CachedTaskMember(callee, st) || EncodingMember(m, target, callee, st, f, pc, add))
                {
                    if (st.Path.K != false) Next();
                    return;
                }
                if (callee.Key == "Microsoft.FSharp.Core.LanguagePrimitives::get_GenericEqualityComparer()System.Collections.IEqualityComparer"
                    && callee.ReferencedAssembly == "FSharp.Core" && UnusedComparer(m, r))
                {
                    Push(NullLiteral);
                    Next(); return;
                }
                string[] typeArgs = OwnerArguments(f, callee.TypeArgs.Select(t => Subst(t, f.TypeArgs)).ToArray());
                string[] methodArgs = callee.MethodArgs.Select(t => Subst(t, f.TypeArgs)).ToArray();
                if (code == ILOpCode.Call && methodArgs is [var writerType] && NonNullWriterCast(m, callee, writerType))
                {
                    Val writerValue = stack[^1];
                    if (writerValue is { Obj: not null, Ref: null })
                    {
                        Split(st, writerValue, add, method, pc);
                        return;
                    }
                    if (!NotNull(writerValue, "checks the runtime type")) return;
                    if (writerValue.Ref is not { } source || !_regions[source.Mem].IsObject)
                        throw new Unsupported($"a cast to {TypeShort(writerType)} of something not an object");
                    if (!MatchesReferenceType(source.Mem, writerType))
                    {
                        ExceptionCheck(st, Cond.False, "System.InvalidCastException",
                            $"casts a {TypeShort(_regions[source.Mem].RequireLayout().Type)} to {TypeShort(writerType)}", f, pc);
                        return;
                    }
                    stack[^1] = writerValue with { Null = null };
                    Next(); return;
                }
                if (code == ILOpCode.Call && CollectorCall(callee, typeArgs, st, f, pc))
                {
                    if (st.Path.K != false) Next();
                    return;
                }
                if (code == ILOpCode.Call && callee.Key == "System.GC::SuppressFinalize(Object)Void"
                    && WriterWithoutFinalizer(method, callee, stack[^1]))
                {
                    Pop();
                    Next(); return;
                }
                if (!callee.HasThis && callee.Key == "System.Object::ReferenceEquals(Object,Object)Boolean")
                {
                    RequireFrameworkMember(callee);
                    Push(_s.FromCond(Cmp("=")));
                    Next(); return;
                }
                if (_deterministic && ChangingRead(callee, st, f, pc, code == ILOpCode.Callvirt))
                {
                    if (st.Path.K != false) Next();
                    return;
                }
                if (RecordBuilderSnapshot(callee, methodArgs, st, f, pc) || SequenceCall(callee, methodArgs, st, f, pc))
                {
                    if (st.Path.K != false) Next();
                    return;
                }
                if (callee.Key == "System.Runtime.CompilerServices.RuntimeHelpers::IsBitwiseEquatable()Boolean`1" && !UsesZeroCore())
                {
                    RequireFrameworkMember(callee);
                    if (methodArgs is not [var bitType] || !PrimitiveRules.Integral(Primitive(bitType)))
                        throw new Unsupported("IsBitwiseEquatable for this element type");
                    Push(OneIndex);
                    Next(); return;
                }
                if (FormatsText(callee, methodArgs, st, f, pc) || IntegerMember(callee, st, f, pc) || ParseTime(callee, st, f, pc) || NullableCall(callee, typeArgs, st, f, pc) || TimeCall(callee, st, f, pc))
                {
                    Next(); return;
                }
                if (GuidComparison(callee, methodArgs))
                {
                    Val b = Pop();
                    Val a = callee.HasThis ? Load(st, PopRef(), SlotOf("System.Guid"), f, pc) : Pop();
                    if (a.Width != 128 || b.Width != 128)
                        throw new Unsupported("unexpected Guid operands");
                    var same = _s.Compare("=", a, b);
                    Push(_s.FromCond(MethodName(callee.Key) == "op_Inequality" ? _s.Not(same) : same));
                    Next(); return;
                }
                if (code == ILOpCode.Callvirt && callee.Key == "System.Object::GetType()System.Type" && callee.HasThis
                    && CollectionTypeTest(m, stack[^1], ref r, out var exactType))
                {
                    RequireFrameworkMember(callee);
                    if (!NotNull(Pop(), "calls GetType")) return;
                    Push(_s.FromCond(exactType));
                    Next(); return;
                }
                if (callee.Key.StartsWith("System.Threading.Volatile::Read(", StringComparison.Ordinal))
                {
                    if (!FrameworkVolatileRead(m, target) || callee.HasThis
                        || callee.Sig.ParameterTypes is not [var parameter] || !parameter.EndsWith('&'))
                        throw new Unsupported("an unrecognized implementation of " + Short(callee.Key));
                    RefV at = Pop().Ref ?? throw new Unsupported("Volatile.Read of something not a ref");
                    Push(Load(st, at, SlotOf(callee.Sig.ReturnType == "!!0" ? methodArgs[0] : callee.Sig.ReturnType), f, pc));
                    Next(); return;
                }
                if (TokenCall(callee, st, f, pc))
                {
                    Next(); return;
                }
                if (CleanupCallback(callee))
                {
                    RunCleanup(callee, f, st, r.Offset, add);
                    return;
                }
                if (ZeroRun(callee))
                {
                    RunCatch(callee, methodArgs, f, st, pc, r.Offset, add);
                    return;
                }
                if (InlineBufferCall(callee, methodArgs, st, f, pc) || ImmutableToArray(callee, methodArgs, st, f, pc) || ListCopyCall(callee, methodArgs, st, f, pc))
                {
                    if (st.Path.K != false) Next();
                    return;
                }
                if (m.IsFSharp && FSharpMember(callee) &&
                    AsyncWorkflowCall(callee, methodArgs, st, f, pc, r, add)) return;
                if (callee.Key is ListMapSignature or ListFilterCall or ListGroupCall && FSharpMember(callee) && !callee.HasThis &&
                    TransformList(callee, methodArgs, st, f, pc,
                        (target, args) => Invoke(target, args, [], out var value) ? value : null))
                {
                    if (st.Path.K != false) Next();
                    return;
                }
                if (methodArgs.Length == 2 && CollectionFold(callee, methodArgs, st, f, pc,
                        (target, args) => Invoke(target, args, [], out var value) ? value : null, out bool dies)
                    || Special(callee, typeArgs, methodArgs, st, f, pc, out dies))
                {
                    if (!dies) Next();
                    return;
                }
                if (FSharpMember(callee) && BindFirst(callee, code, typeArgs, st, f, pc))
                {
                    Next();
                    return;
                }
                if (!callee.HasThis && callee.Key is OptionBind or ResultBind && FSharpMember(callee))
                {
                    var (invoke, argument, stop) = BindPaths(callee, methodArgs, Pop());
                    var stopped = st.Fork(r.Offset, _s.And(st.Path, _s.Not(invoke)));
                    stopped.Stack[^1] = stop;
                    add(stopped);
                    st.Path = _s.And(st.Path, invoke);
                    if (st.Path.K == false) return;
                    Push(argument);
                    callee = ResolveInvocation(stack, [methodArgs[0], Subst(callee.Sig.ReturnType, methodArgs)]);
                    typeArgs = methodArgs = [];
                }
                else if (FSharpMember(callee) && FunctionCall(callee, code, typeArgs, methodArgs, stack) is { } function)
                {
                    callee = function;
                    typeArgs = methodArgs = [];
                }
                string key = callee.Key;
                if (callee.Def is null)
                    throw new Unsupported("a call to " + key + ", not in the assemblies given");
                if (typeArgs.Length > 0)
                {
                    var owner = DeclaringType(callee.Def);
                    bool union = GenericUnionRoot(owner) != null && IsGenerated(callee.Def) && methodArgs.Length == 0;
                    bool factory = !callee.HasThis && methodArgs.Length == 0 && (WrapperPayload(owner) != null || union) &&
                        callee.Def.M.FSharpMapping(callee.Def.M.R.GetMethodDefinition(callee.Def.H).GetCustomAttributes(),
                            Module.FSharpKind.UnionCase, out _);
                    if (!(FieldGetter(callee) || FieldAccessor(callee, setter: true) || factory ||
                        union && (IsCtor(callee.Def) || MethodName(key) == "get_Tag")) ||
                        !ClosedFSharpClass(owner + "<" + string.Join(",", typeArgs) + ">"))
                        throw new Unsupported("a member of a generic type: " + Short(key));
                    var fn = callee.Def;
                    callee = callee with { Sig = fn.M.R.GetMethodDefinition(fn.H).DecodeSignature(new TypeText(fn.M), typeArgs) };
                    methodArgs = typeArgs;
                }
                // Some JIT intrinsics have a throwing stub in place of a body.
                var def = callee.Def;
                if (world.Types.GetValueOrDefault("System.Object")?.M == def.M && !UsesZeroCore() &&
                    def.M.Has(def.M.R.GetMethodDefinition(def.H).GetCustomAttributes(),
                        "System.Runtime.CompilerServices.IntrinsicAttribute", exact: true) &&
                    def.M.R.GetMethodDefinition(def.H).RelativeVirtualAddress is > 0 and var rva)
                {
                    var body = def.M.Pe.GetMethodBody(rva);
                    var il = Instructions(new Frame { Method = def, Il = body.GetILReader() }, annotated: false, scanOnly: true);
                    if (il != null && il.Any(i => i.Code == ILOpCode.Throw) && il.All(i => i.Code != ILOpCode.Ret))
                        throw new Unsupported("a throwing intrinsic stub " + key);
                }
                if (TrustedContract(callee.Def)) RequireClauses(callee.Def);
                else if (_opaqueTargets.Contains(def) || OpaqueHelper(def) || PolicyOpaque(callee, def))
                {
                    if (_tracksEffects && UsesScopedContract(def))
                        throw new Unsupported("cannot track calls through an opaque helper: " + def.Key);
                    // Only the first call can decide whether the proof takes
                    // on the assumption. Later ones would ask about a longer
                    // path each time and change nothing in the report.
                    // If an unsupported instruction is reached, retry with
                    // the original pruning at every opaque call.
                    if (!PruneCalls && OpaqueAssumptions.Contains(callee.Key))
                        DeferredOpaquePath = true;
                    else if (!Feasible(st.Path)) return;
                    CheckOpaqueHelper(callee);
                    var arguments = new Val[callee.Sig.ParameterTypes.Length];
                    for (int i = arguments.Length - 1; i >= 0; i--) arguments[i] = Pop();
                    Push(OpaqueResult(callee, arguments, st, f));
                    Next(); return;
                }
                // A record's == or != with null: a null test.
                if (code == ILOpCode.Call && RecordEquality(callee.Def)
                    && (stack[^1].IsNullLiteral || stack[^2].IsNullLiteral))
                {
                    Val b = Pop(), a = Pop();
                    Cond isNull = Smt.NullOf(a.IsNullLiteral ? b : a);
                    bool equality = callee.Def.M.R.GetString(callee.Def.M.R.GetMethodDefinition(callee.Def.H).Name) == "op_Equality";
                    Push(_s.FromCond(equality ? isNull : _s.Not(isNull)));
                    Next(); return;
                }
                world.InterfaceSlots.TryGetValue(callee.Def, out var interfaceRule);
                if (code == ILOpCode.Callvirt && Overridable(callee.Def))
                {
                    // On an object of a known type: the override it has. (On
                    // null: no call, the check below fails.)
                    Val self = stack[^(callee.Sig.ParameterTypes.Length + 1)];
                    if (self.Ref is { } at && at.Mem != EmptyRegion() && _regions[at.Mem] is { IsObject: true, Exact: true } exact)
                        callee = Override(callee, exact.RequireLayout().Type);
                    else if (self.Ref is { } receiver && _regions[receiver.Mem] is { IsObject: true, Fields: { } layout }
                        && SealedOverride(callee, layout.Type) is { } implementation)
                        callee = implementation;
                    else if (key == ProviderUtcNow && callee.HasThis && FrameworkTime(OffsetType))
                    {
                        RequireFrameworkMember(callee);
                        if (!NotNull(Pop(), "calls GetUtcNow")) return;
                        Push(ProviderRead(st, f, pc));
                        Next(); return;
                    }
                    else if (!self.IsNullLiteral && !(self.Ref is { } e && e.Mem == EmptyRegion()))
                    {
                        // A guard or checked Ensures may have ruled out
                        // the open writer before virtual dispatch split.
                        if (self.Ref is { } other && _otherWriters.Contains(other.Mem) && !CallFeasible(st.Path))
                            return;
                        var error = new Unsupported("a virtual call to " + Short(key));
                        if (self.Ref is { } unresolved) _openCall = (error, unresolved.Mem);
                        throw error;
                    }
                }
                // F# may use callvirt here. A constructor proof took its object as new, fields
                // zero; a base or chained call runs it on one that may not be.
                bool baseConstructor = false;
                if (key.Contains("::.ctor(", StringComparison.Ordinal)
                    && Contracts(callee.RequireDefinition()).Has && !LayoutOf(key[..key.IndexOf("::", StringComparison.Ordinal)]).IsValueType)
                {
                    var parent = m.R.GetTypeDefinition(m.R.GetMethodDefinition(method.H).GetDeclaringType()).BaseType;
                    if (!IsCtor(method) || parent.IsNil || m.TypeName(parent) != DeclaringType(callee.RequireDefinition())
                        || PreservedInvariant(callee.RequireDefinition()) == null)
                        throw new Unsupported($"a call to the constructor {Short(key)}, whose proof takes its object as new");
                    baseConstructor = true;
                }
                var cargs = PopArgs(callee, methodArgs, callee.HasThis ? 1 : 0);
                if (callee.HasThis)
                {
                    Val self = Pop();
                    if (code == ILOpCode.Callvirt && !NotNull(self, "calls " + Short(key)[(Short(key).IndexOf("::") + 2)..]))
                        return;
                    // call (not callvirt) doesn't check: `this` may stay null.
                    if (self.Row != null && !FieldGetter(callee))
                        throw new Unsupported(RowFieldsOnly);
                    cargs[0] = self.Clo is { } closure && callee.Def is { } body && body.M.IsFSharp
                        && closure.Type == DeclaringType(body) ? self
                        : self.Row != null ? self
                        : self.Ref is { } at ? new("this", 0, null, Ref: at, Null: code == ILOpCode.Call ? self.Null : null)
                        : self.Obj is not null ? self
                        : throw new Unsupported(key.StartsWith("System.String::", StringComparison.Ordinal)
                            ? "unsupported instance call to " + key : "a call on something not an object");
                }
                Pass? interfacePass = null;
                if (interfaceRule != null)
                {
                    var site = Where(method, pc);
                    interfacePass = new Pass { Where = site, CallSite = site, CallSiteMethod = method, CallSitePc = pc,
                        Interface = Short(interfaceRule.Slot.Key) };
                    if (cargs[0].Ref is not { } receiver || _regions[receiver.Mem].Fields is not { } layout
                        || !world.Implementations.TryGetValue(callee.RequireDefinition(), out var rules)
                        || rules.GetValueOrDefault(layout.Type)?.Contains(interfaceRule) != true)
                        throw new Unsupported($"unverified implementation of {Short(interfaceRule.Slot.Key)}");
                    if (layout.Type != DeclaringType(callee.RequireDefinition()) && Contracts(callee.RequireDefinition()).Has
                        && InvariantOf(layout.Type) is { } receiverInvariant)
                        st.Path = RunInvariant(receiverInvariant, cargs[0], st.Path, st.Mem,
                            $"breaks the invariant of {TypeShort(layout.Type)} before calling {Short(interfaceRule.Slot.Key)}", site, method, pc);
                    st.Path = InterfaceEntry(interfaceRule, interfacePass, cargs, st.Path, st.Mem);
                    InterfaceChecks.Add(callee.RequireDefinition());
                }
                if (!Invoke(callee, cargs, methodArgs, out Val? result, baseConstructor,
                    directContinuation: !baseConstructor && interfaceRule == null))
                    return;
                if (interfaceRule != null && interfacePass != null && Contracts(callee.RequireDefinition()).Has)
                {
                    // Invoke already records a dependency on this body and
                    // checks recursive calls before we use its guarantee.
                    interfacePass.After = true;
                    interfacePass.Result = result;
                    st.Path = InterfaceEntry(interfaceRule, interfacePass, cargs, st.Path, st.Mem);
                }
                string returns = Subst(callee.Sig.ReturnType, methodArgs);
                if (returns != "Void")
                {
                    Slot slot = CallSlot(returns);
                    Val value = StoreTo(result ?? throw new Unsupported("missing return value for " + key), slot);
                    Push(f.NoOverflow ? TypedInteger(value, slot) : value);
                }
                Next(); return;
            }
            case ILOpCode.Box:
            {
                // A struct boxed: a new object holding its bytes. A reference
                // (F#'s isNull boxes its argument) is boxed as itself, as IL
                // defines it.
                var boxed = MetadataTokens.EntityHandle(r.ReadInt32());
                string parameter = m.TypeName(boxed);
                if (CaptureHole(m, boxed, st, f, pc, ref r) || GenericFormatting(f, st, pc, parameter, ref r))
                {
                    Next(); return;
                }
                string type = Subst(parameter, f.TypeArgs);
                if (type == RuneEnumerator && stack[^1].Sequence?.Text != null)
                {
                    if (Allocates(st, "boxes " + type, f, pc)) return;
                    Next(); return;
                }
                if (BoxPreservesReference(type) || (IsFSharpList(type) || IsImmutableSequence(type) && !IsImmutableArray(type)) && (stack[^1].List != null || stack[^1].IsNullLiteral))
                {
                    Next(); return;
                }
                if (IsImmutableArray(type))
                {
                    // A boxed default array isn't null, but it can't be read.
                    Val unboxed = Pop();
                    if (Smt.NullOf(unboxed) is { K: not false } unset && Feasible(_s.And(st.Path, unset)))
                        throw new Unsupported("an ImmutableArray used as an interface or object before !IsDefault is known");
                    if (Allocates(st, "boxes " + type, f, pc)) return;
                    Push(unboxed with { Null = null });
                    Next(); return;
                }
                Slot slot = SlotOf(type);
                if (Allocates(st, "boxes " + type, f, pc)) return;
                if (slot.Type is null || !world.Types.ContainsKey(slot.Type) || world.Enums.ContainsKey(slot.Type))
                    throw new Unsupported("boxing a " + type);
                Layout l = LayoutOf(type);
                Val v = Pop();
                _regions.Add(new($"boxed {TypeShort(type)} at {Where(method, pc)}", Smt.Const((ulong)l.Size, 64), IsObject: true, Logical: true, Fields: l, Exact: true));
                int region = _regions.Count - 1;
                st.Mem = st.Mem.SetItem(region, ZeroMem());
                var at = new RefV(region, Smt.Const(0, 64));
                // Boxing copies the entire typed struct, including empty
                // and multi-field union cases.
                Store(st, at, v, l.Size, f, pc, slot);
                Push(new("object", 0, null, Ref: at, Null: Cond.False));
                Next(); return;
            }
            case ILOpCode.Isinst or ILOpCode.Castclass or ILOpCode.Unbox_any:
            {
                var targetHandle = MetadataTokens.EntityHandle(r.ReadInt32());
                string target = Subst(m.TypeName(targetHandle), f.TypeArgs);
                RequireKnownCollectionType(stack[^1]);
                if (code == ILOpCode.Isinst && KnownIterator(stack[^1]) != null &&
                    FrameworkType(m, targetHandle, "System.IDisposable"))
                {
                    Next(); return;
                }
                if (target == RuneSequence && stack[^1].Sequence?.Text != null)
                {
                    Next(); return;
                }
                // F# passes an ImmutableArray to ForAll as an IEnumerable.
                if (code == ILOpCode.Unbox_any && stack[^1].List?.Raw is var (_, element) &&
                    (target == $"System.Collections.Generic.IEnumerable`1<{element}>" || target == $"System.Collections.Generic.IReadOnlyList`1<{element}>"))
                {
                    Next(); return;
                }
                if (IsChoiceType(target))
                {
                    Val input = Pop();
                    Cond match = ChoiceCaseMatches(input, target);
                    if (code == ILOpCode.Isinst)
                    {
                        // A failed test has no choice identity, tag or payload.
                        Cond present = _s.And(_s.NonZero(input), match);
                        var failed = st.Fork(r.Offset, _s.And(st.Path, _s.Not(present)));
                        failed.Stack.Add(NullLiteral);
                        failed.Resolved = true; // Keep null separate at the consuming instruction.
                        add(failed);
                        st.Path = _s.And(st.Path, present);
                    }
                    else
                    {
                        Cond valid = _s.Or(Smt.NullOf(input), match);
                        NumericGuard(st, valid, "casts to the wrong F# choice case", f, pc, "System.InvalidCastException");
                        st.Path = _s.And(st.Path, valid);
                    }
                    if (st.Path.K == false) return;
                    Push(input);
                    Next(); return;
                }
                // unbox.any to a class is castclass (F#'s :?>); to a struct
                // it reads the struct a box holds.
                if (code == ILOpCode.Unbox_any && SlotOf(target) is not { Kind: 'r', Type: not null })
                {
                    Val box = Pop();
                    if (!NotNull(box, "unboxes"))
                        return;
                    if (box.Ref is not { } boxAt || !_regions[boxAt.Mem].IsObject || !world.Types.ContainsKey(target))
                        throw new Unsupported("unboxing a " + target);
                    string boxed = _regions[boxAt.Mem].RequireLayout().Type;
                    // One of an open type (an interface's) may hold the target.
                    if (boxed != target && !_regions[boxAt.Mem].Exact)
                        throw new Unsupported($"unboxing {_regions[boxAt.Mem].Name}, which may be a {TypeShort(target)}, as one");
                    // An enum and its underlying type (or another enum of it)
                    // unbox as each other; other numbers aren't decided here.
                    string Underlying(string t) => world.Enums.TryGetValue(t, out string? u) ? Primitive(u) : Primitive(t);
                    bool Number(string t) => world.Enums.ContainsKey(t) || t.StartsWith("System.", StringComparison.Ordinal) && !t[7..].Contains('.');
                    if (boxed != target && Underlying(boxed) != Underlying(target))
                    {
                        if (Number(boxed) && Number(target))
                            throw new Unsupported($"unboxing {TypeShort(boxed)} as {TypeShort(target)}");
                        Oblige(st, Cond.False, $"unboxes {TypeShort(boxed)} as {TypeShort(target)}", method, pc);
                        return;
                    }
                    // widened as a load is (a byte enum's 255 isn't -1)
                    Slot ts = SlotOf(target);
                    if (ts.Number != NumberKind.Bits)
                        throw new Unsupported("unboxing a " + target);
                    Val raw = LoadMem(st.Mem, boxAt, LayoutOf(target).Size);
                    Push(ts.Kind == 's' && ts.Type is null || world.Enums.ContainsKey(target) ? _s.Resize(raw, ts.StackWidth, ts.Signed) : raw);
                    Next(); return;
                }
                Val v = Pop();
                if (code == ILOpCode.Castclass && target == "Int32[]" &&
                    WholeArray(v) is int cloned && _arrayClones.Contains(cloned))
                {
                    Push(v);
                    Next(); return;
                }
                if (ListCaseCast(v, target, code == ILOpCode.Isinst, st, f, pc, out var cast))
                {
                    Push(cast);
                    Next(); return;
                }
                if (v.IsNullLiteral || v.Ref is { } none && none.Mem == EmptyRegion())
                {
                    Push(v);  // null is any type
                    Next(); return;
                }
                if (v.Ref is not { } at || !_regions[at.Mem].IsObject)
                    throw new Unsupported($"a type test ({TypeShort(target)}) of something not an object");
                Region of = _regions[at.Mem];
                string own = of.RequireLayout().Type;
                // Only a runtime type test sees a boxed X as Nullable<X>.
                // Signature primitives have short names, which may also name
                // unrelated user types. Don't guess in that case.
                const string nullable = NullableType + "<";
                if (target.StartsWith(nullable, StringComparison.Ordinal) && target.EndsWith('>'))
                {
                    target = target[nullable.Length..^1];
                    if (Enum.TryParse<PrimitiveTypeCode>(target, out _))
                    {
                        if (world.Types.ContainsKey(target))
                            throw new Unsupported("a type test with ambiguous nullable argument " + target);
                        target = "System." + target;
                    }
                }
                if (MatchesReferenceType(at.Mem, target))
                    Push(v);
                else if (code == ILOpCode.Isinst)
                    Push(NullLiteral);
                else
                {
                    // CLR reference casts preserve null. An incompatible
                    // non-null object throws, including for unbox.any.
                    Cond isNull = Smt.NullOf(v);
                    ExceptionCheck(st, isNull, "System.InvalidCastException",
                        $"casts a {TypeShort(own)} to {TypeShort(target)}", f, pc);
                    if (isNull.K == false)
                        return;
                    st.Path = _s.And(st.Path, isNull);
                    Push(NullLiteral);
                }
                Next(); return;
            }
            case ILOpCode.Ldfld or ILOpCode.Ldflda or ILOpCode.Stfld:
            {
                int fieldToken = r.ReadInt32();
                if (edit?.FieldToken is int replacementField) fieldToken = replacementField;
                string fieldName = FieldName(m, fieldToken);
                if (code == ILOpCode.Ldfld && stack[^1] is { Smt: "value pair", Items: { } pair } &&
                    fieldName is TextValuePair + "::Item1" or TextValuePair + "::Item2")
                {
                    Pop();
                    Push(fieldName.EndsWith("Item1", StringComparison.Ordinal) ? pair.Peek() : pair.Pop().Peek());
                    Next(); return;
                }
                if (ClosureModelled(fieldName[..fieldName.LastIndexOf("::", StringComparison.Ordinal)]))
                {
                    // Only an immediate readonly token call may consume a captured
                    // field by address. Its value cannot change during the call.
                    if (code == ILOpCode.Ldflda && !ReadsToken(m, r))
                        throw new Unsupported("the address of a captured variable");
                    Val? cv = code == ILOpCode.Stfld ? Pop() : null;
                    Val co = Pop();
                    if (co.Clo is not { } clo)
                        throw new Unsupported("a closure field of something not a closure");
                    if (cv != null)
                    {
                        if (clo.Depth < _indices.Count)
                            throw new Unsupported("a quantified predicate that changes a captured variable");
                        if (!clo.Fields.TryAdd(fieldName, cv))
                            throw new Unsupported("a captured variable written twice, or on two paths (" + fieldName + "): not modelled");
                    }
                    else
                        Push(clo.Fields.TryGetValue(fieldName, out Val? got) ? got : throw new Unsupported("a captured variable read before it is set"));
                    Next(); return;
                }
                if (code == ILOpCode.Ldfld && stack[^1].Row is { Members: { } fields } record)
                {
                    if (!NotNull(Pop(), "uses a field")) return;
                    if (FieldOwner(fieldName) != record.Layout.Type
                        || !fields.TryGetValue(fieldName[(record.Layout.Type.Length + 2)..], out var member))
                        throw new Unsupported("unknown list record field " + fieldName);
                    Push(member);
                    Next(); return;
                }
                var (l, offset, slot) = Field(m, fieldToken, f);
                Val? v = code == ILOpCode.Stfld ? StoreTo(Pop(), slot) : null;
                Val o = Pop();
                if ((o.IsNullLiteral || o.Ref is not null || o.Row != null) && !NotNull(o, "uses a field"))
                    return;
                if (o.Ref is not { } at)
                {
                    // An array element is a copy that nothing may write, so the
                    // address of a struct in it is only good for a field read.
                    // Its value can stand for it when that read comes next. A
                    // method could write through it, and lose the write.
                    bool reads = code == ILOpCode.Ldfld || code == ILOpCode.Ldflda && IsStruct(slot) && ReadsFieldNext(m, r);
                    if (o.Row is { } row)
                    {
                        if (!reads || row.Layout != l)
                            throw new Unsupported(RowFieldsOnly);
                        if (slot.Kind == 'o')
                        {
                            if (PruneCalls && HasSymbolicAssumption && !CallFeasible(st.Path)) return;
                            throw new Unsupported("reading an object reference from a record array element");
                        }
                        o = row.Fields;
                    }
                    else if (!l.IsValueType)
                        throw new Unsupported($"a field of something not an object ({l.Type})");
                    if (!reads || o.Width != ByteRanges.Bits(l.Size))
                        throw new Unsupported($"a field of something not an object ({l.Type})");
                    if (slot.Kind is 'o' or 'z' or 'a')
                    {
                        Val id = _s.Name($"((_ extract {8 * offset + 31} {8 * offset}) {o.Smt})", 32);
                        Push(slot.Kind == 'z' ? StringOf(id) : slot.Kind == 'a' ? ArrayFrom(st.Path, id, slot, $"value {o.Smt} {offset}") : ObjectFrom(id, slot.RequireType(), $"value {o.Smt} {offset}"));
                        Next(); return;
                    }
                    Val bits = _s.Name($"((_ extract {8 * offset + slot.Bits - 1} {8 * offset}) {o.Smt})", slot.Bits);
                    if (slot.Cases != null)
                    {
                        Push(ReadCase(bits, slot, $"value {o.Smt} {offset}"));
                        Next(); return;
                    }
                    if (slot.Number == NumberKind.Float && slot.Bits == 32)
                        _s.Singles?.NoteSource(bits.Smt, o.Smt, (ulong)offset);
                    Val fieldValue = ReadScalar(bits, slot);
                    Push(f.NoOverflow ? TypedInteger(fieldValue, slot) : fieldValue);
                    Next(); return;
                }
                // A field of raw memory (an array or span read as a struct):
                // its layout here has no padding, the target's has.
                if (!_regions[at.Mem].Logical)
                    throw new Unsupported($"a field of {l.Type} in raw memory, laid out here as no target does");
                var field = new RefV(at.Mem, _s.Binary("bvadd", at.Offset, Smt.Const((ulong)offset, 64)));
                if (_machine?.Aggregate != null && _aggregateEnvelopes.TryGetValue(at.Mem, out var envelope))
                {
                    if (code != ILOpCode.Ldfld || field.Offset.K != (ulong)envelope.Offset)
                        throw new Unsupported("[Aggregate] cannot read envelope metadata or modify an envelope");
                    Push(envelope.Payload);
                    Next(); return;
                }
                if (v != null && slot.FieldParameter is { } parameter)
                    CheckGenericStore(st, at.Mem, parameter, v, fieldName, method, pc);
                if (slot.Cases is { } cases)
                {
                    if (code == ILOpCode.Ldflda)
                        throw new Unsupported("the address of an F# option or result field");
                    int bytes = slot.Bits / 8;
                    if (v is null)
                    {
                        OneField(field, bytes, null);
                        Oblige(st, InBounds(field, bytes), "reads outside its memory", method, pc);
                        string version = MemoryVersion(st.Mem, field.Mem);
                        Push(ReadCase(LoadMem(st.Mem, field, bytes), slot, $"{version} {field.Offset.Smt}",
                            storage: (field, version)));
                    }
                    else
                    {
                        Oblige(st, ValidCase(v, cases, st, method, pc), $"stores a null payload in {Short(FieldName(m, fieldToken))}", method, pc);
                        Store(st, field, PackCase(v, cases, st.Path), bytes, f, pc);
                        StoredCaseLists(field, st.Mem[field.Mem], cases, v);
                    }
                    Next(); return;
                }
                if (slot.Kind is 'z' or 'l' or 'D')
                {
                    // A string ID or an F# collection descriptor, never an address.
                    if (code == ILOpCode.Ldflda && IsImmutableArray(slot.Type))
                    {
                        OneField(field, 8, null);
                        Oblige(st, InBounds(field, 8), "reads outside its memory", method, pc);
                        Push(new("held value", 0, null, Held: new(false, -1) { Field = (field, slot, fieldName) }));
                        Next(); return;
                    }
                    if (code == ILOpCode.Ldflda)
                        throw new Unsupported(slot.Kind switch
                        {
                            'D' => "the address of an F# map field",
                            'l' => "the address of an F# list field",
                            _ => "the address of a field holding a string"
                        });
                    int size = slot.Bits / 8;
                    OneField(field, size, null);
                    if (v is null)
                    {
                        Oblige(st, InBounds(field, size), "reads outside its memory", method, pc);
                        Val bits = LoadMem(st.Mem, field, size);
                        Push(slot.Kind switch
                        {
                            'D' => ReadMapField(bits, slot),
                            'l' => ReadListField(bits, slot, MemoryVersion(st.Mem, field.Mem), field, fieldName),
                            _ => StringOf(bits)
                        });
                    }
                    else
                    {
                        if (RequiredField(slot, method.M, l.Type) && Smt.NullOf(v) is { K: not false } stored && _constructing == 0)
                            Oblige(st, _s.Not(stored), $"stores null in {Short(FieldName(m, fieldToken))}, which its type says can't be", method, pc);
                        if (slot.Kind == 'l')
                            CheckListElements(st, v, slot, $"stores a list with a null element in {Short(fieldName)}", method, pc);
                        var bits = slot.Kind switch
                        {
                            'D' => PackMapField(v, slot),
                            'l' => PackListField(v, slot),
                            // The two runs allocate distinct storage. Compare the
                            // actual characters of computed record fields.
                            _ when _compareMutation || _deterministic => SequenceStringId(v, st, f),
                            _ => StringIdToStore(v, st.Path)
                        };
                        Store(st, field, bits, size, f, pc);
                        if (slot.Kind == 'l' && (v.List ?? (IsImmutableSequence(slot.Type) ? EmptySequence(FunctionalTypes(slot.Type!)[0]).List : null)) is { } list)
                            StoredListField(field, st.Mem[field.Mem], slot, list);
                    }
                    Next(); return;
                }
                if (slot.Kind == 'a')
                {
                    // A field holding an array: its id.
                    if (code == ILOpCode.Ldflda)
                        throw new Unsupported("the address of a field holding an array");
                    OneField(field, 4, null);
                    if (v is null)
                    {
                        Oblige(st, InBounds(field, 4), "reads outside its memory", method, pc);
                        string version = st.Mem.TryGetValue(field.Mem, out string? fn) ? fn : Initial(field.Mem);
                        Push(ArrayFrom(st.Path, LoadMem(st.Mem, field, 4), slot, $"{version} {field.Offset.Smt}"));
                    }
                    else
                    {
                        if (slot.Nullness == 1 && Smt.NullOf(v) is { K: not false } stored
                            && !InitialNullWriterBuffer(method, at.Mem, fieldName))
                            Oblige(st, _s.Not(stored), $"stores null in {Short(FieldName(m, fieldToken))}, which its type says can't be", method, pc);
                        foreach (int k in ObjectRegions(v))
                            if (!_regions[k].PreExisting)
                                _escaped.Add(k);
                        Store(st, field, ArrayId(v) ?? throw new Unsupported("unmodelled array reference in field store"), 4, f, pc);
                    }
                    Next(); return;
                }
                if (slot.Kind == 'o')
                {
                    // A field holding an object: its id.
                    if (code == ILOpCode.Ldflda)
                        throw new Unsupported("the address of a field holding an object");
                    OneField(field, 4, null);
                    if (v is null)
                    {
                        Oblige(st, InBounds(field, 4), "reads outside its memory", method, pc);
                        Val held = FieldObject(st, field, slot.RequireType(), Where(method, pc));
                        if (slot.Opaque && slot.Nullness == 1 && _initializing < 0)
                            AssumesInitialized.Add(l.Type);
                        if (slot.NonNullElements && held.Obj is { } obj)
                            held = held with { Obj = obj with { NonNullElements = true } };
                        if (slot.DefaultComparer && held.Obj is { } dictionary)
                            held = held with { Obj = dictionary with { DefaultComparer = true } };
                        Push(held);
                    }
                    else
                    {
                        // A caller can rely on this field after an await even
                        // when the writer is a separately checked sync helper.
                        // Enumerated workflows already validate each state field
                        // at the transition boundary, with the command history.
                        bool stateField = _machine is { InductiveStep: null } machine && machine.State.Slot.Type == l.Type;
                        if ((slot.Nullness == 1 || !stateField && RequiredField(slot, method.M, l.Type))
                            && Smt.NullOf(v) is { K: not false } stored)
                            Oblige(st, _s.Not(stored), $"stores null in {Short(FieldName(m, fieldToken))}, which its type says can't be", method, pc);
                        foreach (int k in ObjectRegions(v))
                            if (!_regions[k].PreExisting)
                                _escaped.Add(k);
                        var storedId = ObjectId(v) ?? throw new Unsupported("unmodelled object reference in field store");
                        Store(st, field, storedId, 4, f, pc);
                        // Reading a known object back from this exact memory version
                        // needs neither a pool slot nor a split. A write or await
                        // creates a new version and invalidates the lookup.
                        if (_awaits && storedId.K is > 0 && v.Ref is { } storedRef)
                        {
                            // Field reads attach element nullability to the descriptor.
                            // Use the concrete id so distinct references stay distinct at joins.
                            string type = slot.RequireType();
                            _loaded[ObjectKey(FieldLocation(st.Mem, field), type)] =
                                new(storedId.Smt, 0, null, Ref: storedRef, Null: Cond.False, Obj: new([storedRef.Mem], Type: type));
                        }
                    }
                    Next(); return;
                }
                if (code == ILOpCode.Ldflda)
                {
                    // Different receivers give different interior addresses.
                    // Finish the nested read before merging their values.
                    if ((_s.RecordHead || _builderReads.Contains(l.Type)) && IsStruct(slot) && ReadsFieldNext(m, r))
                    {
                        // Keep the receiver split through every intermediate struct.
                        if (_builderReads.Contains(l.Type)) _builderReads.Add(slot.RequireType());
                        st.Resolved = true;
                    }
                    Push(new("ref", 0, null, Ref: field));
                }
                else if (v is null)
                    Push(Load(st, field, slot, f, pc));
                else
                    Store(st, field, v, slot.Bits / 8, f, pc, slot);
                Next(); return;
            }
            default:
                throw new Unsupported($"IL {code} in {Short(method.Key)}");
        }
    }

    // A reference that is one of several objects: a path for each (that
    // object, each use of the reference in the state too), one for null, and
    // a failure where it can be one not modelled.
    void Split(State st, Val o, Action<State> add, MethodRef method, int pc)
    {
        if (o.Obj?.IdentityOnly == true) throw new Unsupported(RowIdentityOnly);
        Val id = new(o.Smt, 32, o.K);
        Cond any = Cond.False;
        void Fork(Cond c, int? region)
        {
            if (st.ResolvedIds != null && st.ResolvedIds.TryGetValue(o.Smt, out var known) && known != region)
                return;
            State s = st.Fork(st.Pc, _s.And(st.Path, c));
            s.ResolvedIds = st.ResolvedIds?.SetItem(o.Smt, region);
            Val Swap(Val v)
            {
                if (v is not { Obj: not null, Ref: null } || v.Smt != o.Smt)
                    return v;
                // A whole-array span and its array may have joined on the
                // same id. Resolve each according to its own kind.
                if (region is not int k)
                    return v.Obj.Type == "array span"
                        ? new("span", 0, null, Span: new(EmptyRegion(), Smt.Const(0, 64), Smt.Const(0, 32),
                            v.Obj.Regions.Select(r => _regions[r].ElemBytes).FirstOrDefault(1)), Null: Cond.True)
                        : NullLiteral;
                return _regions[k].ArrayOf is not null
                    ? new(v.Obj.Type == "array" ? "array" : "span", 0, null, Span: new(k, Smt.Const(0, 64), _regions[k].ArrayLen ?? throw new Unsupported("missing array length"), _regions[k].ElemBytes))
                    : new(v.Smt, 0, null, Ref: new(k, Smt.Const(0, 64)), Null: Cond.False, Obj: v.Obj);
            }
            for (int i = 0; i < s.Stack.Count; i++) s.Stack[i] = Swap(s.Stack[i]);
            for (int i = 0; i < s.Args.Length; i++) s.Args[i] = Swap(s.Args[i]);
            for (int i = 0; i < s.Locals.Length; i++) s.Locals[i] = Swap(s.Locals[i]);
            s.Resolved = true;
            add(s);
        }
        foreach (int k in o.Obj!.Regions)
        {
            Cond isK = _s.Compare("=", id, IdOf(k));
            any = _s.Or(any, isK);
            Fork(isK, k);
        }
        Cond isNull = Smt.NullOf(o);
        if (isNull.K != false) Fork(isNull, null);
        // A record test becomes a Boolean outside this frame. An ID with
        // no return path cannot stand for a false predicate. Keep every
        // alias and the fresh representative supplied by ObjectFrom.
        if (_s.RecordHead)
        {
            if (o.Obj.Beyond is string limit) throw new Unsupported(limit);
            _s.Defs.Append($"(assert (=> {st.Path.Smt} (or {any.Smt} {isNull.Smt})))\n");
        }
        // Past what is modelled: a failure even where the callee's own
        // checks are quiet (its contract run at a call), or that object's
        // paths would just be gone.
        if (o.Obj.Beyond is not null && st.Path.K != false && _constructing > 0)
            _quietDoubts++;
        else if (o.Obj.Beyond is string why && st.Path.K != false)
            _obligations.Add(new(st.Path, _s.Or(any, isNull), why, Where(method, pc), method, pc));
    }

    // The methods a virtual call can run: the one named when nothing can
    // override it, each override on a closed hierarchy; null when an
    // assembly not read could add one.
    List<MethodRef>? Targets(Callee callee)
    {
        if (callee.Def is null) return null;
        if (!Overridable(callee.Def))
            return [callee.Def];
        try
        {
            var md = callee.Def.M.R.GetMethodDefinition(callee.Def.H);
            string owner = callee.Def.M.TypeName(md.GetDeclaringType());
            if (ConcreteTypes(owner) is not { } types)
                return null;
            var list = new List<MethodRef>();
            foreach (string t in types)
            {
                // One whose body isn't in the assemblies read may do anything.
                if (Override(callee, t).Def is not { } d)
                    return null;
                if (!list.Contains(d))
                    list.Add(d);
            }
            return list;
        }
        catch (Unsupported) { return null; }
    }

    // C#'s generated == and != of a record class: `o != null` is a null
    // test, and the comparison reads only. Only when every class the record
    // can be (sealed, or each of a closed hierarchy), and each record it
    // derives from, has the Equals and EqualityContract the compiler wrote:
    // `left.Equals(right)` runs the actual class's, which runs its bases',
    // and one written by hand may answer or do anything. (A record struct
    // has neither <Clone>$ nor EqualityContract: not recognized, so its ==
    // runs as written.)
    bool RecordEquality(MethodRef method) => RecordClasses(method) is not null;

    // The record classes (with every base record) whose generated Equals a
    // record's == or != can run; null when it isn't one, or a hand-written
    // or unknown Equals or EqualityContract could run.
    List<(Module M, TypeDefinition T)>? RecordClasses(MethodRef method)
    {
        var md = method.M.R.GetMethodDefinition(method.H);
        if (method.M.R.GetString(md.Name) is not ("op_Equality" or "op_Inequality")
            || !method.M.Has(md.GetCustomAttributes(), "CompilerGeneratedAttribute"))
            return null;
        var own = method.M.R.GetTypeDefinition(md.GetDeclaringType());
        if (!own.GetMethods().Any(h => method.M.R.GetString(method.M.R.GetMethodDefinition(h).Name) is "<Clone>$" or "get_EqualityContract"))
            return null;
        string owner = method.M.TypeName(md.GetDeclaringType());
        // Its static constructor runs first and may throw: with one, the
        // call is left as written (Run skips it).
        if (IsValueType(method.M, own) || ConcreteTypes(owner) is not { } classes
            || own.GetMethods().Any(c => method.M.R.GetString(method.M.R.GetMethodDefinition(c).Name) == ".cctor"))
            return null;
        var list = new List<(Module, TypeDefinition)>();
        foreach (string t in classes)
        {
            for (string? n = t; n is not null and not "System.Object"; )
            {
                if (!world.Types.TryGetValue(n, out var d) || d is not var (m, h))
                    return null;
                var td = m.R.GetTypeDefinition(h);
                foreach (var mh in td.GetMethods())
                {
                    var e = m.R.GetMethodDefinition(mh);
                    if (m.R.GetString(e.Name) is "Equals" or "get_EqualityContract" && !m.Has(e.GetCustomAttributes(), "CompilerGeneratedAttribute"))
                        return null;
                }
                // An IL .override can fill an Equals or EqualityContract slot
                // with a method of another name: not the compiler's.
                foreach (var ih in td.GetMethodImplementations())
                {
                    var impl = m.R.GetMethodImplementation(ih);
                    if (MethodName(world.Resolve(m, impl.MethodDeclaration).Key) is "Equals" or "get_EqualityContract")
                        return null;
                }
                if (!list.Contains((m, td)))
                    list.Add((m, td));
                n = td.BaseType.IsNil ? null : m.TypeName(td.BaseType);
            }
        }
        return list;
    }

    // Whether comparing two of a record may write memory: its fields compare
    // by EqualityComparer<T>.Default, which for numbers, bools, chars, enums
    // and strings reads only; another type's Equals may do anything.
    bool RecordFieldsWrite(MethodRef method)
    {
        foreach (var (m, td) in RecordClasses(method) ?? throw new Unsupported("unknown record layout"))
            foreach (var fh in td.GetFields())
            {
                var fd = m.R.GetFieldDefinition(fh);
                if ((fd.Attributes & FieldAttributes.Static) != 0)
                    continue;
                string ft = fd.DecodeSignature(new TypeText(m), null);
                if (ft is "String" or "System.String" || world.Enums.ContainsKey(ft))
                    continue;
                if (TrySlotOf(ft) is { Kind: 's', Type: null or "Boolean" })
                    continue;
                return true;
            }
        return false;
    }

    // Could a virtual call land somewhere else (an override)?
    static bool Overridable(MethodRef method)
    {
        var md = method.M.R.GetMethodDefinition(method.H);
        if ((md.Attributes & MethodAttributes.Virtual) == 0 || (md.Attributes & MethodAttributes.Final) != 0)
            return false;
        var td = method.M.R.GetTypeDefinition(md.GetDeclaringType());
        return (td.Attributes & TypeAttributes.Sealed) == 0;
    }

    static Val Use(Val v) => v.Width < 0 ? throw new Unsupported("a local of type " + v.Smt["unsupported: ".Length..]) : v;

    static int ArgCount(string key)
    {
        string p = key[(key.IndexOf('(') + 1)..key.IndexOf(')')];
        return p.Length == 0 ? 0 : p.Split(',').Length;
    }

    Val StoreTo(Val v, Slot slot, string? type = null)
    {
        if (v.Copy is { } copy)
            return slot.Kind == 'S' && slot.Type == "array" || slot.Why == copy.Item + "[]"
                ? v : throw new Unsupported("storing an array copy outside a local");
        if (ReferenceEquals(v, InvariantProvider))
            throw new Unsupported("storing CultureInfo.InvariantCulture");
        if (slot.Kind == 'Z' || v.Scores != null)
        {
            string? expected = v.Scores switch
            {
                null => null,
                WindowRange { Memory: null } => "Prove/TextWindows",
                Subset => "Prove/Subset",
                WindowRange => "Prove/IntWindows",
                _ => "Prove/Scores"
            };
            return expected != null && (slot.Type == expected || slot.Type == expected.Replace("/", "")) ? v : throw new Unsupported("incompatible score source");
        }
        if (slot.Kind == 'I')
            return v.IsNullLiteral || KnownIterator(v) is { } iterator &&
                (slot.Type == "System.IDisposable" || slot.Type == ListEnumerator + "<" + iterator.Item + ">" ||
                    ImmutableEnumerator(slot.Type!) && slot.Type!.EndsWith("<" + iterator.Item + ">", StringComparison.Ordinal) || slot.Type == IteratorType + "<" + iterator.Item + ">")
                ? v : throw new Unsupported("a local of type " + slot.Type);
        // F# can spill a null IEnumerable across the finally that disposes
        // a comprehension's enumerator, then discard it after the leave.
        if (slot.Kind == 'E' && OpenName(slot.RequireType()) == EnumerableType &&
            (v.IsNullLiteral || KnownItems(v, FunctionalTypes(slot.Type!)[0]) || v.List is { Keep: null }))
            return v;
        if (v.Query != null)
            return slot.Kind == 'E' && slot.Type == EnumerableType + "<" + v.Query.Output + ">"
                ? v : throw new Unsupported("storing a LINQ query outside an IEnumerable<T> local");
        if (slot.Kind == 'E' || v.Sequence != null)
            return v.Sequence != null && (v.Sequence.Text == null ? slot.Type == IntSequence : slot.Type is RuneEnumerator or RuneSequence)
                ? v : throw new Unsupported("unsupported sequence storage");
        if (slot.Kind == 'Y')
            return v.List?.Length.K == 0 ? v : throw new Unsupported("storing a live F# list collector");
        if (slot.Kind == 'W')
            return v.Workflow != null && slot.Type == AsyncType + "<" + v.Workflow.Result + ">"
                ? v : throw new Unsupported("unknown F# async workflow");
        if (slot.Kind == 'G')
            return ReferenceEquals(v, slot.Type switch
            {
                "Prove/CellSet" => _grid?.Selection,
                "Int32[][]" => _integerGrid?.Input,
                _ => _grid?.Input
            })
                ? v : throw new Unsupported("different grid inputs");
        if (slot.Kind == 'k')
            return ReferenceEquals(v, UnknownToken) || v.Cancellation != null ? v : throw new Unsupported("unknown cancellation token");
        if (slot.Kind == 'C')
            return v.IsNullLiteral || v.Ref is { Offset.K: 0 } cell && _regions[cell.Mem].Fields?.Type == slot.Type
                ? v : throw new Unsupported("an unknown F# reference cell");
        if (slot.Kind == 'R')
            return v.IsNullLiteral || v.Ref != null || WholeArray(v) != null || v.Table is { Region: >= 0 } || v.Smt == "read-only list" || v.List?.Raw != null
                ? v : throw new Unsupported("an unknown collection view");
        if (slot.Kind == 'u')
            return v.IsNullLiteral ? v : throw new Unsupported("a non-null F# unit argument");
        if (v.Row != null)
            return slot.Kind == 'r' && (slot.Type == v.Row.Layout.Type || slot.Type == "System.Object")
                ? v : throw new Unsupported("an array element used as another type");
        if (slot.Kind == 'Q')
            return v.IsNullLiteral || v.Strings is { } seq && (seq.Length is null) == (slot.Type == StringList)
                ? v : throw new Unsupported("a string list or array from another type");
        if (v.Strings != null) throw new Unsupported("a string list or array stored as another type");
        if (slot.Kind == 'D')
            return v.Table != null || v.IsNullLiteral ? v : throw new Unsupported("a collection from another type");
        if (slot.Kind == 'l')
            return v.IsNullLiteral || v.List != null && v.List.Raw?.Item == (IsImmutableSequence(slot.Type) ? FunctionalTypes(slot.Type!)[0] : null)
                ? v : throw new Unsupported(IsImmutableSequence(slot.Type) ? "an unknown immutable collection" : "an unknown F# list");
        if (slot.Kind == 'J')
            return v.IsNullLiteral || v.Choice?.Type == ChoiceType(slot.RequireType()).Type
                ? v : throw new Unsupported("an incompatible F# choice");
        if (slot.Kind == 'V')
            return v.Case != null ? v : throw new Unsupported("an unknown F# value option or result");
        if (slot.Kind == 'p')
            return v.Some != null || v.IsNullLiteral ? v : throw new Unsupported("an option from another type");
        // null kept in an array or object: memory of no bytes, null always.
        if (v.IsNullLiteral && slot.Type is "array")
            return new("null", 0, null, Span: new(EmptyRegion(), Smt.Const(0, 64), Smt.Const(0, 32), Math.Max(slot.ElemBytes, 1)), Null: Cond.True);
        if (v.IsNullLiteral && slot.Kind == 'r' && slot.Type is not null)
            return new("null", 0, null, Ref: new(EmptyRegion(), Smt.Const(0, 64)), Null: Cond.True);
        if (slot.Kind == 'P')
            return v.IsNullLiteral || v.Smt == "pair" && v.Items != null ? v : throw new Unsupported("an unknown F# pair");
        if (slot.Kind == 'c')
            return v.Clo is not null ? v : throw new Unsupported("a closure from something else");
        if (slot.Kind == 'S')
            return v.Span is not null || v.Smt == "mixed" || IsArrayRef(v) && (v.Obj!.Type == "array span") == (slot.Type != "array") ? v : throw new Unsupported("a span from something else");
        if (slot.Kind == 'a')
            return ArrayId(v) is not null ? v : throw new Unsupported("an array field set to something not a whole array");
        if (slot.Kind == 'r')
        {
            if (_machine != null && slot.Type == "System.Collections.IEqualityComparer" && v.Smt == "generic equality") return v;
            if (slot.Type == TaskType && ReferenceEquals(v, CachedCompletion)) return v;
            if (slot.Type == "System.Object" && v.List != null) return v;
            if (slot.Type == "System.Object" && v.Smt is "array" or "string")
                throw new Unsupported(v.Smt == "array" ? "an array passed as object" : "a string passed as object");
            return v.Ref is not null || v.Obj is not null || v.Smt == "mixed" ? v : throw new Unsupported("a ref from something else");
        }
        // (An array kept in an object field: a read of it gives objects
        // only, so not yet.)
        if (slot.Kind == 'o' && (WholeArray(v) is not null || v.Obj?.Type is "array" or "array span" || ObjectRegions(v).Any(r => _regions[r].ArrayOf is not null)))
            throw new Unsupported("an array kept in a field of type " + (slot.Type ?? "object"));
        if (slot.Kind == 'o')
            return v.IsNullLiteral || ObjectId(v) is not null ? v : throw new Unsupported("an object field set to something not an object");
        if (slot.Kind is 't' or 'z')
            return v.Span is not null || v.Smt == "mixed" || v.Smt == "null" ? v : throw new Unsupported("a string from something else");
        if (v.Span is not null || v.Ref is not null || v.Held is not null)
            throw new Unsupported("a span or ref kept as a number");
        if (slot.StackWidth < 0)
            throw new Unsupported("a local of type " + slot.Why);
        if (v.Width < 0)
            throw new Unsupported("a local of type " + v.Smt["unsupported: ".Length..]);
        if (v.Width == 0)
            throw new Unsupported("a string or object as a value");
        if (!ScalarLayout.CompatibleStore(v.Number == slot.Number, v.Number == NumberKind.Bits, v.Width, slot.StackWidth))
            throw new Unsupported("storing incompatible numeric types");
        Val r = _s.Resize(v, slot.StackWidth, slot.Signed);
        return slot.Bits < slot.StackWidth ? _s.Narrow(r, slot.Bits, slot.Signed, slot.StackWidth) : r;
    }

    public int? Bound;

    // Numeric slots share the IL stack and memory. Decimal values need
    // packing only when stored in a byte-addressed region.
    Val ZeroScalar(Slot slot) => slot.Type == OffsetType ? OffsetConstant(default)
        : slot.Number == NumberKind.Decimal ? _s.DecimalValue("0")
        : Smt.Const(0, slot.StackWidth) with { Number = slot.Number };

    Val FreshScalar(string name, Slot slot, bool utcClock = false)
    {
        if (slot.Number == NumberKind.Decimal) return FreshDecimal(name);
        var value = _s.Fresh(name, slot.Bits) with { Number = slot.Number };
        // Constructor replay and history witnesses also create arguments here.
        AssumeTicks(value.Smt, slot.Type);
        return slot.Type == OffsetType ? value with { OffsetTicks = utcClock ? Smt.Const(0, 64) : AnyOffset(value) } : value;
    }

    Val ReadScalar(Val bits, Slot slot)
    {
        if (slot.Number == NumberKind.Decimal) return UnpackDecimal(bits);
        if (slot.Type is "System.DateTime" or "System.DateTimeOffset" && FrameworkTime(slot.Type))
            bits = DecodeDateTicks(bits);
        if (slot.Type == DateOnlyType && FrameworkTime(slot.Type))
        {
            var last = Smt.Const((ulong)DateOnly.MaxValue.DayNumber, 32);
            bits = _s.Ite(_s.Compare("bvule", bits, last), bits, last);
        }
        return _s.Resize(bits, slot.StackWidth, slot.Signed) with { Number = slot.Number };
    }

    void NumericGuard(State st, Cond ok, string what, Frame f, int pc, string? exception = null)
    {
        if (exception != null && TracksExceptions(f, pc))
        {
            if (exception == "System.OverflowException") OverflowCheck(st, ok, what, f, pc);
            else ExceptionCheck(st, ok, exception, what, f, pc);
            return;
        }
        _indices.TryPeek(out string? index);
        Oblige(st, ok, what, f.Method, pc, stopsScan: index, exception: exception);
        st.Path = _s.And(st.Path, ok);
    }

    static Val PopNumber(State st)
    {
        Val v = st.Stack[^1];
        st.Stack.RemoveAt(st.Stack.Count - 1);
        return v;
    }

    const string SignedBigMul = "System.Math::BigMul(Int32,Int32)Int64";
    const string UnsignedBigMul = "System.Math::BigMul(UInt32,UInt32)UInt64";

    bool NumericCall(Callee callee, State st, Frame f, int pc)
    {
        string key = callee.Key;
        if (!key.StartsWith("System.", StringComparison.Ordinal)) return false;
        string type = key[..key.IndexOf("::", StringComparison.Ordinal)];
        if (ConvertsIntegerToDecimal(callee))
        {
            RequireFrameworkMember(callee);
            st.Stack.Add(IntegerDecimal(PopNumber(st), callee.Sig.ParameterTypes[0]));
            return true;
        }
        if (SingleToInt32Bits(callee))
        {
            // Keep the original bits, including negative zero and NaN payloads.
            if (PopNumber(st) is not { Number: NumberKind.Float, Width: 32 } value)
                throw new Unsupported("expected a Single at BitConverter.SingleToInt32Bits");
            st.Stack.Add(value with { Number = NumberKind.Bits, View = IntegerView.Signed });
            return true;
        }
        if (!NumericCalls.NumericType(type))
            return false;
        if (key is SignedBigMul or UnsignedBigMul && !callee.HasThis && !UsesZeroCore())
        {
            RequireFrameworkMember(callee);
            // The full product of two 32-bit operands fits the matching
            // 64-bit type. Extend both operands before multiplying.
            bool signed = key == SignedBigMul;
            Val y = _s.Resize(PopNumber(st), 64, signed);
            Val x = _s.Resize(PopNumber(st), 64, signed);
            st.Stack.Add(_s.Binary("bvmul", x, y) with { View = ScalarLayout.ViewOf(signed) });
            return true;
        }
        string name = MethodName(key);
        var parameters = callee.Sig.ParameterTypes;
        if (ScalarLayout.AbsoluteInteger(key, callee.ReferencedAssembly ?? ""))
        {
            RequireFrameworkMember(callee);
            var x = PopNumber(st);
            var min = Smt.Const(NumericModel.SignMask(x.Width), x.Width);
            NumericGuard(st, _s.Not(_s.Compare("=", x, min)), "overflows (Math.Abs of MinValue)", f, pc, "System.OverflowException");
            var zero = Smt.Const(0, x.Width);
            var abs = _s.Ite(_s.Compare("bvslt", x, zero), _s.Binary("bvsub", zero, x), x);
            st.Stack.Add(abs with { View = IntegerView.Signed });
            return true;
        }
        if (type is "System.Math" or "System.MathF")
        {
            if (parameters.Length == 0) return false;
            type = NumericCalls.MathTarget(type, parameters[0]);
            if (type.Length == 0) return false;
        }
        if (name == ".ctor" && type == "System.Decimal")
        {
            Val value = DecimalConstructor(callee, st, f, pc);
            RefV at = PopNumber(st).Ref ?? throw new Unsupported("decimal constructor without an address");
            Store(st, at, value, 16, f, pc, ScalarSlot("Decimal"));
            return true;
        }
        if (!NumericCalls.Arguments(parameters.Length, callee.HasThis, parameters.Contains("Object")))
            throw new Unsupported("a call to " + key);
        Val? b = parameters.Length == 2 ? PopNumber(st) : null;
        Val? a = parameters.Length >= 1 ? PopNumber(st) : null;
        if (callee.HasThis)
        {
            if (PopNumber(st).Ref is not { } at)
                throw new Unsupported("a call to " + key);
            b = a;
            a = Load(st, at, SlotOf(type), f, pc);
        }
        Val result = type == "System.Decimal" ? DecimalCall(callee, name, a, b, st, f, pc)
            : FloatCall(callee, name, type, a, b, st, f, pc);
        st.Stack.Add(result);
        return true;
    }

    // Calls handled by name. Returns false for an ordinary call.
    bool Special(Callee callee, string[] typeArgs, string[] methodArgs, State st, Frame f, int pc, out bool dies)
    {
        string key = callee.Key;
        MethodRef method = f.Method;
        dies = false;
        var stack = st.Stack;
        Val Pop() { Val v = stack[^1]; stack.RemoveAt(stack.Count - 1); return v; }
        if (RepeatedTextMember(callee, methodArgs, st, f, pc)) return true;
        if (OrdinalMember(callee, typeArgs, methodArgs, st, f, pc)) return true;
        if (EnumFolderCall(callee, typeArgs, st, f, pc, out dies)
            || FunctionalMember(callee, typeArgs, methodArgs, st, f, pc))
            return true;
        if (FSharpMember(callee) && !callee.HasThis && key == AdaptFolder && typeArgs.Length == 3)
        {
            // Adapt returns its argument only for a matching optimized closure.
            FunctionTarget(stack[^1], typeArgs);
            return true;
        }
        if (TupleItem(callee) is >= 0 and var item && (stack[^1].IsNullLiteral || stack[^1] is { Smt: "pair", Items: not null }))
        {
            RequireFrameworkMember(callee);
            NumericGuard(st, _s.Not(Smt.NullOf(stack[^1])), "reads an item of a null pair", f, pc, "System.NullReferenceException");
            // An Error can leave the entire Ok tuple at its default value.
            // The null guard has no normal successor in that case.
            dies = stack[^1].IsNullLiteral || st.Path.K == false;
            if (!dies) stack[^1] = stack[^1].Items!.ElementAt(item);
            return true;
        }
        if (_purity != null && ConsoleMember(callee)
            && Short(key) is "System.Console::Write" or "System.Console::WriteLine")
        {
            CheckPurity(st, Cond.False, "writes to the console", method, pc, f.Caller);
            dies = true;
            return true;
        }
        if (f.NoAlloc && IsNativeAlloc(callee))
        {
            dies = Allocates(st, "calls " + Short(key), f, pc);
            if (!dies)
            {
                // A throw later in the contract block may exclude this path.
                for (int i = ArgCount(key); i > 0; i--) Pop();
                stack.Add(_s.Fresh($"allocated{_results++}", nativeWidth));
            }
            return true;
        }
        if (ImmutableCall(callee, typeArgs, methodArgs, st, f, pc) || ImmutableView(callee, typeArgs, st, f, pc) ||
            QueueMember(callee, typeArgs, st, f, pc) || TableMember(callee, typeArgs, methodArgs, st, f, pc))
            return true;
        if (NumericCall(callee, st, f, pc))
            return true;
        if (key.StartsWith("System.Runtime.Intrinsics.", StringComparison.Ordinal))
        {
            if (Vector128Member(callee, st, f, pc)) return true;
            if (key.EndsWith("::get_IsSupported()Boolean", StringComparison.Ordinal) && !callee.HasThis &&
                callee.Def?.M == world.Types["System.Object"]?.M && callee.Def != null)
            {
                Intrinsics.Add(SoftwareIntrinsicPath);
                stack.Add(Smt.Const(0, 32));
                return true;
            }
            throw new Unsupported("hardware intrinsic " + Short(key));
        }
        if (key.StartsWith("System.Diagnostics.Debug::Assert(", StringComparison.Ordinal))
        {
            for (int i = ArgCount(key); i > 1; i--) Pop();
            Assertion(f, st);
            Oblige(st, _s.NonZero(Pop()), "fails a Debug.Assert", method, pc);
            return true;
        }
        if (key.StartsWith("System.Environment::FailFast(", StringComparison.Ordinal)
            || key.StartsWith("System.Diagnostics.Debug::Fail(", StringComparison.Ordinal))
        {
            Oblige(st, Cond.False, key.Contains("::Fail(") ? "calls Debug.Fail" : "calls FailFast", method, pc);
            dies = true;
            return true;
        }
        // zerocore's checks fail through ThrowHelpers.Fail: a throw under a
        // Catch.Run, FailFast otherwise. Either way the path ends there.
        // The compiler's own throw helpers (a switch expression that matched
        // nothing ends in one): the path ends there too.
        if (key.StartsWith("Internal.Runtime.CompilerHelpers.ThrowHelpers::Fail(", StringComparison.Ordinal)
            || CompilerThrowHelper(callee))
        {
            Oblige(st, Cond.False, "throws", method, pc);
            dies = true;
            return true;
        }
        if (key == "System.Object::.ctor()Void"
            || FunctionBaseCtor(callee) && stack[^1].Clo is not null
                && IsCtor(method) && PlainFieldCtor(method))
        {
            Pop();
            return true;
        }
        if (ModelledArgumentGuard(callee))
        {
            string? parameter = TextOf(Pop());
            Val? other = callee.Sig.ParameterTypes.Length == 3 ? Pop() : null;
            CheckArgumentGuard(callee, Pop(), other, parameter, st, f, pc);
            return true;
        }
        // Result means nothing outside the method that stated the Ensures.
        if (Short(key) == ContractType + "Result" && method.M.IsFSharp
            // A predicate of the Ensures sees its method's result.
            && (f.Pass is null ? !_lambdaResult.TryPeek(out var outer) || outer is null : pc >= Contracts(method).BlockEnd))
        {
            stack.Add(FreshResult(methodArgs[0]) ?? throw new Unsupported("an Ensures inlined from a helper. Mark the helper NoInlining"));
            return true;
        }
        if (key.StartsWith(ContractType, StringComparison.Ordinal))
            return ContractMember(Short(key)[ContractType.Length..], ArgCount(key), methodArgs, st, f, pc);
        if (key == RuleMarker)
        {
            Cond matches = _s.NonZero(Pop());
            RecordRule(f, pc, st.Path, TextOf(Pop()), matches);
            return true;
        }
        if (key.StartsWith("Prove::ConcurrentAsync(", StringComparison.Ordinal))
            throw new Unsupported("call Prove.ConcurrentAsync directly in a [ConcurrentProve] spec");
        if (key.StartsWith("Prove::Concurrent(", StringComparison.Ordinal))
            throw new Unsupported("call Prove.Concurrent directly in a [ConcurrentProve] spec");
        if (key is AcyclicMarker or NodesMarker or SameNodesMarker or DisjointMarker or SortedMarker or SameNodeSetMarker
            or ForestMarker or MoveSlotMarker or ForestNodesMarker or ChildMovedMarker
            or DisjointTreesMarker or ChildSlotMarker or InsertSlotMarker or ChildInsertedMarker or ChildRemovedMarker
            or ChildReplacedMarker or RecursiveRemovalMarker or ChildCollectionMarker or TreeMarker or ManyTreeMarker
            or PermutationMarker or OrderMarker or TreeNodesMarker or MirrorMarker or SameTreeMarker or InOrderMarker or TreeKeysMarker)
        {
            var start = f.Il;
            start.Offset = 0;
            string prefix = start.ReadByte() == (byte)ILOpCode.Newobj
                ? " The compiled method starts with newobj before the marker. Check for a captured lambda." : "";
            throw new Unsupported("node markers require a standalone spec starting with Acyclic or IsTree. " +
                $"Unrecognized {Short(key)} at {Where(method, pc)}.{prefix}");
        }
        if (key == "Prove::PrefixSet(String,String,String,Char,Char,Int32)Void`1" && methodArgs is [var indexType])
        {
            CheckPrefixSet(indexType, st, f, pc);
            return true;
        }
        if (_grid != null && GridMarker(key, st, f, pc)) return true;
        // F# declares its score marker types at namespace scope.
        if (method.M.IsFSharp && key.StartsWith("Prove::", StringComparison.Ordinal))
            key = key.Replace("ProveIntWindows", "Prove/IntWindows").Replace("ProveTextWindows", "Prove/TextWindows")
                .Replace("ProveScores", "Prove/Scores").Replace("ProveSubset", "Prove/Subset");
        if (key == RemovedMinima && !callee.HasThis && methodArgs.Length == 0)
        {
            RemovalMarker(st, f, pc);
            return true;
        }
        if (key is MaxSubsets or SumSubset or MinSubset && !callee.HasThis && methodArgs.Length == 0)
        {
            SubsetMarker(key, st, f, pc);
            return true;
        }
        if (key is WindowsMarker or CountWindowsMarker or IntWindowsMarker or SumWindowsMarker
            or MinScores or MaxScores or MaxWindowCount)
        {
            ScoreMarker(key, st, f, pc);
            return true;
        }
        if (key is ModelReadMarker or ModelWriteMarker || CallCheck(key))
        {
            ModelMarker(key, st, f, pc);
            return true;
        }
        if (key == UseContractMarker)
        {
            if (method != _self || !_modelHints.Contains(pc))
                throw new Unsupported("put Prove.UseContract immediately after Requires and Ensures on the function being checked");
            Pop();
            return true;
        }
        if (key == "Prove::Assume(Boolean)Void")
        {
            AssumeIn(st, _s.NonZero(Pop()), f, "");
            return true;
        }
        if (key is Modifies or ReadOnlyMarker)
        {
            if (f.Pass is not { After: false } pass || pc >= Contracts(f.Method).BlockEnd)
                throw new Unsupported("Prove.Modifies outside a contract or loop header");
            DeclareSegment(pass.Writes ??= new WriteFrame(pass.Entry), st, f, pc, key == ReadOnlyMarker);
            return true;
        }
        if (key == Permutation)
        {
            Val array = Pop();
            if (f.Pass is not { After: true } pass)
                throw new Unsupported("Prove.EnsuresPermutation outside a postcondition");
            // A caller with no permutation goal needs no count assumptions.
            if (_countedByte is null && pass.CallSite is not null)
                return true;
            if (_countedByte is null || array.Span is not { ElemBytes: 1 } a || a.Start.K != 0
                || !pass.Entry.TryGetValue(a.Mem, out string? before) || !st.Mem.TryGetValue(a.Mem, out string? after))
                throw new Unsupported("Prove.EnsuresPermutation needs a byte array present on entry");
            Cond same = _s.And(_s.Not(Smt.NullOf(array)), _s.Compare("=", ByteCount(a.Mem, before), ByteCount(a.Mem, after)));
            if (pass.CallSite is not null)
                st.Path = _s.And(st.Path, same);
            else
                _obligations.Add(new(st.Path, same, "breaks Prove.EnsuresPermutation", pass.Where, method, pc));
            return true;
        }
        if (key == LoopInvariant)
            throw new Unsupported("Prove.Invariant outside a supported loop header");
        if (key == "Prove::Decreases(Int64)Void")
        {
            Decreases(Pop(), st, f, pc);
            return true;
        }
        if (key == "Prove::UpTo(Int32,Int32)Void")
        {
            // Narrowing the path for one symbolic element would erase
            // matches while still claiming a proof about the entire array.
            if (_indices.Count > 0)
                throw new Unsupported("Prove.UpTo inside a quantified predicate");
            // A length bound, shown with the result: proved up to it only.
            Val max = Pop(), length = Pop();
            if (max.K is not ulong k)
                throw new Unsupported("Prove.UpTo with a bound that isn't a constant");
            int limit = ProofRules.MergeBound(Bound ?? int.MaxValue, k);
            if (limit < 0)
                throw new Unsupported("Prove.UpTo needs a nonnegative length bound");
            Bound = limit;
            st.Path = _s.And(st.Path, _s.Compare("bvsle", length, max));
            return true;
        }
        if (key is "System.String::get_Length()Int32" or "System.String::get_Chars(Int32)Char")
        {
            Val? index = key.Contains("get_Chars") ? Pop() : null;
            Val str = Pop();
            // callvirt's null check, also of a string met with null.
            Cond isNull = Smt.NullOf(str);
            if (isNull.K != false)
            {
                StringThrows(st, _s.Not(isNull), (index is null ? "reads the Length" : "reads a char") + " of null",
                    f, pc, "System.NullReferenceException", stopsScan: _indices.Count == 0 ? null : _indices.Peek());
                if (isNull.K == true)
                {
                    dies = true;
                    return true;
                }
            }
            SpanV text = str.Span ?? throw new Unsupported("a string member on something not a string");
            if (index is null)
                stack.Add(text.Length);
            else
            {
                TextRead(text, index);
                StringThrows(st, _s.Compare("bvult", index, text.Length), "indexes a string out of range", f, pc,
                    "System.IndexOutOfRangeException", stopsScan: _indices.Count == 0 ? null : _indices.Peek());
                var at = new RefV(text.Mem, _s.Binary("bvadd", text.Start, _s.Binary("bvmul", _s.Resize(index, 64, false), Smt.Const(2, 64))));
                stack.Add(PlainBoundary && _indices.Count == 1 && PlainScanText(text)
                    ? Smt.Const('A', 32) : index.K is ulong position && ConstantUnit(text, position) is char unit
                    ? Smt.Const(unit, 32) : _s.Resize(LoadMem(st.Mem, at, 2), 32, false));
            }
            return true;
        }
        if (key.StartsWith("System.String::", StringComparison.Ordinal) && StringMember(callee, st, f, pc, out dies))
            return true;
        if ((key is XmlChar or XmlPair or RuneCategory ||
             key.StartsWith("System.String::", StringComparison.Ordinal) || key.StartsWith("System.Char::", StringComparison.Ordinal))
            && (!UsesZeroCore() || ZeroCharacterOperation(callee))
            && TextMember(callee, st, f, pc, out dies))
            return true;
        if (key == "Prove::SumLargest(Int32[],Int32,Int32)Int64" && !callee.HasThis && methodArgs.Length == 0)
        {
            LargestSumSpec(st, f, pc);
            return true;
        }
        if (ReorderArray(callee, methodArgs, st, f, pc, out dies)) return true;
        if (SortedArrayMember(callee, methodArgs, st, f, pc, out dies)) return true;
        if (callee.Key == ArrayModule + "Copy(!!0[])!!0[]`1" && !callee.HasThis && FSharpMember(callee)
            && methodArgs is [var copyType] && PackedListElement(copyType) && !UsesZeroCore())
        {
            Val source = Pop();
            NumericGuard(st, _s.Not(Smt.NullOf(source)), "calls Array.copy on null", f, pc, "System.ArgumentNullException");
            if (st.Path.K == false) return dies = true;
            var from = source.Span ?? throw new Unsupported("Array.copy on an unresolved array");
            Allocates(st, "calls Array.copy", f, pc, _s.Not(_s.NonZero(from.Length)));
            var copy = NewArray(st, copyType, from.Length, method, pc, shareEmpty: true);
            if (copyType == "Int32" && WholeArray(source) is int original && _regions[original].ArrayOf == "UInt32")
            {
                UseArray(st, original, method, pc);
                st.Mem = st.Mem.SetItem(copy.Span!.Mem, MemoryVersion(st.Mem, original));
            }
            else CopySpan(st, from, copy.Span!, Cond.True, method, pc);
            stack.Add(copy);
            return true;
        }
        if (callee.Key == ArrayModule + "IsEmpty(!!0[])Boolean`1" && !callee.HasThis && FSharpMember(callee))
        {
            Val source = Pop();
            NumericGuard(st, _s.Not(Smt.NullOf(source)), "calls Array.isEmpty on null", f, pc, "System.ArgumentNullException");
            if (st.Path.K == false) return dies = true;
            stack.Add(_s.FromCond(_s.Not(_s.NonZero(ReadArrayLength(st, source, f, pc)))));
            return true;
        }
        if (LinqDeferred(callee, methodArgs, st, f, pc, out dies)
            || LinqConsumer(callee, methodArgs, st, f, pc, out dies)
            || ArrayPredicate(callee, methodArgs, st, f, pc, out dies)
            || NumericAggregate(callee, methodArgs, st, f, pc, out dies)
            || ArraySum(callee, methodArgs, st, f, pc, out dies))
            return true;
        // Array.Empty<T>(), which fsc also uses for [||], returns one shared
        // array. Preserve its identity guard instead of a fresh allocation.
        if (key == "System.Array::Empty()!!0[]`1" && !callee.HasThis && methodArgs.Length == 1
            && !UsesZeroCore())
        {
            RequireFrameworkMember(callee);
            if (f.NoAlloc) throw new Unsupported("initialization of Array.Empty");
            stack.Add(methodArgs[0] == "Byte" ? EmptyBytes(st, method, pc)
                : NewArray(st, methodArgs[0], ZeroIndex, method, pc, shareEmpty: true));
            return true;
        }
        // F#'s Array.zeroCreate: newarr. (A negative count throws.)
        if (key == "Microsoft.FSharp.Collections.ArrayModule::ZeroCreate(Int32)!!0[]`1"
            && callee.ReferencedAssembly == "FSharp.Core" && !callee.HasThis && methodArgs.Length == 1)
        {
            dies = Allocates(st, "new array", f, pc);
            if (!dies)
                stack.Add(NewArray(st, methodArgs[0], Pop(), method, pc, shareEmpty: true));
            return true;
        }
        if (EmptyInputText(callee) || ExceptionResource(callee))
        {
            dies = Allocates(st, "an error message", f, pc);
            if (!dies) stack.Add(UnknownText());
            return true;
        }
        // F#'s String.length: 0 for null.
        if (key == "Microsoft.FSharp.Core.StringModule::Length(String)Int32")
        {
            Val s = Pop();
            stack.Add(s.IsNullLiteral ? Smt.Const(0, 32)
                : _s.Ite(Smt.NullOf(s), Smt.Const(0, 32), (s.Span is { ElemBytes: 2 } sp ? sp : throw new Unsupported("String.length of something not a string")).Length));
            return true;
        }
        if (ZeroCombine(callee, st, f, pc, out dies)) return true;
        if (ZeroSpanQuery(callee))
            return MemoryMember(callee, key == ZeroByteIndex ? ["Byte"] : methodArgs, st, f, pc);
        // Follow the verified BflatLib wrapper to the ZeroCore span constructor.
        if (key is ArrayAsSpan or ArrayAsSpanTail or ArrayAsSpanFull
            && methodArgs is [var elementType] && TrySlotOf(elementType) is { Kind: 's' } elementSlot
            && !IsStruct(elementSlot) && ZeroArraySpan(callee))
            return false;
        if (key.StartsWith("System.MemoryExtensions::", StringComparison.Ordinal)
            || key.StartsWith("System.Array::Copy(", StringComparison.Ordinal)
            || key.StartsWith("System.Span`1::", StringComparison.Ordinal)
            || key.StartsWith("System.ReadOnlySpan`1::", StringComparison.Ordinal))
            RequireFrameworkMember(callee);
        // The list model has no separate backing-array reference to export.
        if (key.StartsWith("System.Runtime.InteropServices.CollectionsMarshal::AsSpan(", StringComparison.Ordinal))
            throw new Unsupported("CollectionsMarshal.AsSpan exposes list storage");
        if (MemoryMember(callee, methodArgs, st, f, pc) || ListMember(callee, typeArgs, st, f, pc, out dies))
            return true;
        if (_indices.Count != 0 && ListViewGetter(callee))
            throw new Unsupported("a predicate reading an unknown list implementation");
        string name = Short(key)[(key.IndexOf("::", StringComparison.Ordinal) + 2)..];
        if (key.StartsWith("System.Span`1::", StringComparison.Ordinal) || key.StartsWith("System.ReadOnlySpan`1::", StringComparison.Ordinal))
            return SpanMember(callee, name, typeArgs, st, f, pc);
        if (key.StartsWith("System.Runtime.InteropServices.MemoryMarshal::GetReference(", StringComparison.Ordinal))
        {
            Val of = Pop();
            SpanV span = of.Span ?? throw new Unsupported("GetReference of something not a span");
            if (_spanData.ContainsValue(span.Mem)) throw new Unsupported("a writable reference to constant span data");
            if (Smt.NullOf(of).K != false)
                throw new Unsupported("GetReference of a span of an array that may be null");
            stack.Add(new("ref", 0, null, Ref: new(span.Mem, span.Start)));
            return true;
        }
        if (key.StartsWith("System.Runtime.CompilerServices.Unsafe::", StringComparison.Ordinal))
            return UnsafeMember(callee, name, methodArgs, st, f, pc);
        return false;
    }

    // The members of String (and F#'s String.length) the prover models:
    // they write no memory and reach none but their strings'.
    bool ModelledStringMember(Callee callee)
    {
        if (XmlCharacterMember(callee) || InvariantCasing(callee)) return true;
        if (callee.Key is "System.String::IndexOf(Char)Int32" or "System.String::IndexOf(Char,Int32)Int32"
            or "System.String::LastIndexOf(Char)Int32" or "System.String::LastIndexOf(Char,Int32)Int32"
            || (TextKey(callee.Key) || callee.Key == RuneValue) && !UsesZeroCore()
            || ZeroCharacterOperation(callee))
        {
            RequireFrameworkMember(callee);
            return true;
        }
        if (EmptyInputText(callee)) return true;
        return callee.Key is "System.String::get_Length()Int32" or "System.String::get_Chars(Int32)Char"
            or "System.String::IsNullOrEmpty(String)Boolean" or "System.String::op_Equality(String,String)Boolean"
            or "System.String::op_Inequality(String,String)Boolean" or "System.String::Equals(String,String)Boolean"
            or "System.String::Equals(String)Boolean" or "System.String::Concat(String,String)String"
            or "System.String::Concat(String,String,String)String" or "System.String::Concat(String,String,String,String)String"
            or "System.String::Substring(Int32)String" or "System.String::Substring(Int32,Int32)String"
            or "Microsoft.FSharp.Core.StringModule::Length(String)Int32";
    }

    static SpanV Text(Val v, string what) => v.Span is { ElemBytes: 2 } sp ? sp : throw new Unsupported(what + " of something not a string");

    // String's members, as .NET documents them (ordinal comparisons; Concat
    // takes null as empty).
    bool StringMember(Callee callee, State st, Frame f, int pc, out bool dies)
    {
        string key = callee.Key;
        dies = false;
        var stack = st.Stack;
        Val Pop() { Val v = stack[^1]; stack.RemoveAt(stack.Count - 1); return v; }
        MethodRef method = f.Method;
        // An instance member's string: null throws.
        bool Live(Val s, string what, ref bool died)
        {
            Cond isNull = Smt.NullOf(s);
            if (isNull.K == false)
                return true;
            if (_constructing == 0)
                ExceptionCheck(st, _s.Not(isNull), "System.NullReferenceException", what + " of null", f, pc);
            else
                _replayNarrowed++;
            if (isNull.K == true)
            {
                died = true;
                return false;
            }
            st.Path = _s.And(st.Path, _s.Not(isNull));
            return true;
        }
        switch (key)
        {
            case "System.String::IsNullOrEmpty(String)Boolean":
            {
                Val s = Pop();
                stack.Add(_s.FromCond(IsNullOrEmpty(s)));
                return true;
            }
            case "System.String::op_Equality(String,String)Boolean" or "System.String::op_Inequality(String,String)Boolean"
                or "System.String::Equals(String,String)Boolean":
            {
                Val b = Pop(), a = Pop();
                Cond eq = StringsEqual(a, b, st.Mem, st.Path);
                stack.Add(_s.FromCond(key.Contains("op_Inequality") ? _s.Not(eq) : eq));
                return true;
            }
            case "System.String::Equals(String)Boolean":
            {
                Val b = Pop(), a = Pop();
                if (Live(a, "calls Equals", ref dies))
                    stack.Add(_s.FromCond(StringsEqual(a, b, st.Mem, st.Path)));
                return true;
            }
            case "System.String::Concat(String[])String" when !UsesZeroCore():
            {
                RequireFrameworkMember(callee);
                Val array = Pop();
                if (array.Strings is not { Region: >= 0, Length.K: <= 64 } seq || Smt.NullOf(array).K != false)
                    throw new Unsupported("String.Concat requires a fresh string array of known length up to 64");
                UseArray(st, seq.Region, method, pc);
                if (seq.Length.K == 1)
                {
                    // A singleton preserves even a non-interned empty string.
                    var at = new RefV(seq.Region, StringOffset(Smt.Const(0, 32)));
                    Val id = LoadMem(st.Mem, at, StringIdBytes);
                    Val empty = StringIdOf(LiteralString(""))!;
                    stack.Add(StringOf(_s.Ite(_s.NonZero(id), id, empty)) with { Null = null });
                    return true;
                }
                var parts = new Val[seq.Length.K.Value];
                for (int i = 0; i < parts.Length; i++)
                {
                    var at = new RefV(seq.Region, StringOffset(Smt.Const((ulong)i, 32)));
                    parts[i] = StringOf(LoadMem(st.Mem, at, StringIdBytes));
                }
                stack.Add(Concat(parts, st, f, pc, interpolation: true));
                return true;
            }
            case "System.String::Concat(String,String)String" or "System.String::Concat(String,String,String)String"
                or "System.String::Concat(String,String,String,String)String":
            {
                var parts = new Val[ArgCount(key)];
                for (int i = parts.Length - 1; i >= 0; i--)
                    parts[i] = Pop();
                stack.Add(Concat(parts, st, f, pc));
                return true;
            }
            case "System.String::IndexOfAny(Char[])Int32" when !UsesZeroCore():
            {
                RequireFrameworkMember(callee);
                var set = Pop();
                var s = Pop();
                if (!Live(s, "calls IndexOfAny", ref dies)) return true;
                StringThrows(st, _s.Not(Smt.NullOf(set)), "null character set", f, pc, "System.ArgumentNullException");
                if (st.Path.K == false) return true;
                stack.Add(SearchIndex(Text(s, "IndexOfAny"), set.Span ?? throw new Unsupported("IndexOfAny set"),
                    [], false, false, st, f, pc));
                return true;
            }
            case "System.String::IndexOf(Char)Int32" or "System.String::IndexOf(Char,Int32)Int32":
            case "System.String::LastIndexOf(Char)Int32" or "System.String::LastIndexOf(Char,Int32)Int32":
            {
                RequireFrameworkMember(callee);
                bool backward = key.StartsWith("System.String::LastIndexOf", StringComparison.Ordinal);
                string name = backward ? "LastIndexOf" : "IndexOf";
                // One fresh result cannot stand for every bound index.
                if (_indices.Count > 1 || _indices.Count == 1 && key.Contains(","))
                    throw new Unsupported($"String.{name} inside a quantified predicate");
                Val? start = key.Contains(",") ? Pop() : null;
                Val needle = _s.Resize(Pop(), 16, false);
                Val s = Pop();
                if (!Live(s, "calls " + name, ref dies)) return true;
                stack.Add(CharacterIndex(Text(s, name), needle, start, backward, st, f, pc));
                return true;
            }
            case "System.String::Substring(Int32)String" or "System.String::Substring(Int32,Int32)String":
            {
                Val? length = key.Contains(",") ? Pop() : null, start = Pop(), s = Pop();
                if (!Live(s, "calls Substring", ref dies))
                    return true;
                SpanV text = Text(s, "Substring");
                // As .NET: the whole string is the string itself.
                if (start.K == 0 && (length is null || length.Smt == text.Length.Smt) && ItselfOrEmpty(s) is { } itself)
                {
                    stack.Add(itself);
                    return true;
                }
                length ??= _s.Binary("bvsub", text.Length, start);
                // ArgumentOutOfRangeException: start or length negative, or
                // past the end.
                Cond inRange = _s.And(_s.Compare("bvule", start, text.Length), _s.Compare("bvule", length, _s.Binary("bvsub", text.Length, start)));
                StringThrows(st, inRange, "takes a substring out of range", f, pc, "System.ArgumentOutOfRangeException");
                // As .NET: an empty one is "".
                if (length.K == 0)
                {
                    stack.Add(LiteralString(""));
                    return true;
                }
                if (f.NoAlloc)
                    Allocates(st, "calls System.String::Substring", f, pc,
                        _s.Or(_s.Not(_s.NonZero(length)), _s.Compare("=", length, text.Length)));
                stack.Add(MadeString(new(text.Mem, _s.Binary("bvadd", text.Start, _s.Binary("bvmul", _s.Resize(start, 64, false), Smt.Const(2, 64))), length, 2), st.Path));
                return true;
            }
        }
        return false;
    }

    // Two strings (either may be null) are equal: both null, or neither and
    // the same chars.
    Cond StringsEqual(Val a, Val b, ImmutableDictionary<int, string> mem, Cond path)
    {
        Cond na = Smt.NullOf(a), nb = Smt.NullOf(b);
        if (a.IsNullLiteral || b.IsNullLiteral)
            return _s.And(na, nb);
        SpanV x = a.Span is { ElemBytes: 2 } xs ? xs : throw new Unsupported("comparing a string with something not a string");
        SpanV y = b.Span is { ElemBytes: 2 } ys ? ys : throw new Unsupported("comparing a string with something not a string");
        // In a Contract.ForAll body the path holds the index's range, and a
        // fact said on it is one of every index (refused): two strings made
        // before the ForAll are what they are on the path that called it,
        // so their facts are said there.
        bool indexed = _indices.Count > 0 && !(MadeBeforeForAll(x) && MadeBeforeForAll(y));
        if (_indices.Count > 0 && !indexed)
            path = _forAllOuterPath;
        Cond live = _s.And(_s.Not(na), _s.Not(nb));
        if (SamePieces(a, b)) return Cond.True;
        if (SameNumberText(a, b) is { } same) return _s.Or(_s.And(na, nb), _s.And(live, same));
        return _s.Or(_s.And(na, nb), _s.And(live, SameText(x, y, mem, _s.And(path, live), indexed)));
    }

    // Does a string's every part (start, length, id) name only what was
    // defined before the outermost ForAll's body ran?
    bool MadeBeforeForAll(SpanV sp)
    {
        // A whole literal is interned even when its first use or its
        // lazy id declaration occurs inside the predicate.
        if (_texts.TryGetValue(sp.Mem, out string? literal) && sp.Start.K == 0 &&
            sp.Length.K == (ulong)literal.Length) return true;
        if (sp.Mem >= _forAllRegions) return false;
        // Resolving a literal's id may itself append a declaration. Scan
        // each new definition once, including those from nested bodies.
        string parts = $"{sp.Start.Smt} {sp.Length.Smt} {IdOfText(sp)?.Smt}";
        if (_forAllCursor < _s.Defs.Length)
        {
            string since = _s.Defs.ToString(_forAllCursor, _s.Defs.Length - _forAllCursor);
            _forAllCursor = _s.Defs.Length;
            foreach (System.Text.RegularExpressions.Match m in System.Text.RegularExpressions.Regex.Matches(
                since, @"\((?:define-fun|declare-const|declare-fun) (\S+)"))
                _forAllNames.Add(m.Groups[1].Value);
        }
        return !SmtToken.Matches(parts).Any(mt => _forAllNames.Contains(mt.Value));
    }

    // Do two strings hold the same chars? When either's length is known (a
    // literal's, say) and short, char by char. Otherwise, two strings with
    // ids (an input's, a field's, a literal's, one stored) are equal when
    // their texts' classes are (str_cls: str_len and str_byte are functions
    // of it, so equal ones have equal chars everywhere, and equality is
    // symmetric and transitive). Compare computed slices over their
    // whole byte ranges. Unequal texts differ somewhere: in length, or at
    // the char of a witness of their own. Those facts are said only on the
    // path that compares them, where neither is null: a span's length is
    // the string's only there (a Substring's may be -1 on a path where it
    // threw).
    int _textDiffs;
    readonly Dictionary<(SpanV, SpanV), Cond> _sliceComparisons = [];
    readonly HashSet<(string, string, int, int, string)> _textPairs = new();
    Cond SameText(SpanV x, SpanV y, ImmutableDictionary<int, string> mem, Cond when, bool indexed)
    {
        if (StorageLayout.SameSpan(x.Mem == y.Mem, x.Start.Smt == y.Start.Smt, x.Length.Smt == y.Length.Smt))
            return Cond.True;
        Cond sameLen = _s.Compare("=", x.Length, y.Length);
        if ((x.Length.K ?? y.Length.K) is ulong n && n <= 64)
        {
            Cond all = sameLen;
            for (ulong k = 0; k < n && all.K != false; k++)
            {
                Val cx = LoadMem(mem, new(x.Mem, _s.Binary("bvadd", x.Start, Smt.Const(2 * k, 64))), 2);
                Val cy = LoadMem(mem, new(y.Mem, _s.Binary("bvadd", y.Start, Smt.Const(2 * k, 64))), 2);
                all = _s.And(all, _s.Compare("=", cx, cy));
            }
            return all;
        }
        Cond same;
        // A slice formed inside a predicate has a different byte range
        // for each index. Keep equality under that binder, including the
        // byte offset, instead of sharing a decision across iterations.
        if (indexed && (x.Id == null || y.Id == null))
        {
            RequireExactWitness("string comparison");
            _s.Nested = true;
            string part(SpanV sp) => $"({MemoryVersion(mem, sp.Mem)} (bvadd {sp.Start.Smt} pos))";
            string count = $"(bvshl ((_ zero_extend 32) {x.Length.Smt}) (_ bv1 64))";
            return _s.And(sameLen, new($"(forall ((pos (_ BitVec 64))) (=> (bvult pos {count}) (= {part(x)} {part(y)})))", null));
        }
        Val? xId = IdOfText(x), yId = IdOfText(y);
        if (xId is not null && yId is not null)
        {
            same = new($"(= (str_cls {xId.Smt}) (str_cls {yId.Smt}))", null);
            // Leave resource classes unconstrained. A counterexample using
            // one stays inconclusive, and no global assertion can make a
            // failure on an independent path depend on the resource.
            if (_resourceIds.Contains(xId.Smt) || _resourceIds.Contains(yId.Smt)) return same;
            // Distinct ids can have identical contents. Bind the byte
            // position inside the predicate so each pair has its own
            // witness to inequality. Equal classes already share all bytes.
            if (indexed && x.Id != null && y.Id != null)
            {
                _s.Nested = true;
                string bytes = $"(bvshl ((_ zero_extend 32) {x.Length.Smt}) (_ bv1 64))";
                Cond equalBytes = new($"(forall ((pos (_ BitVec 64))) (=> (bvult pos {bytes}) (= (str_byte {xId.Smt} pos) (str_byte {yId.Smt} pos))))", null);
                return _s.Or(same, _s.And(sameLen, equalBytes));
            }
            // A lazy id (e.g. after GetBytes) may carry only the length.
            // Keep its class in sync with the original computed bytes.
            if (_madeIds.ContainsKey(x) || _madeIds.ContainsKey(y))
            {
                var equal = SameUnits();
                _s.Defs.Append($"(assert (=> {when.Smt} (= {same.Smt} {equal.Smt})))\n");
                return same;
            }
            // (A witness for each pair of memories: one string can be read
            // through two, a made one's own and its id's.)
            var key = string.CompareOrdinal(xId.Smt, yId.Smt) <= 0 ? (xId.Smt, yId.Smt, x.Mem, y.Mem, when.Smt) : (yId.Smt, xId.Smt, y.Mem, x.Mem, when.Smt);
            if (!_textPairs.Add(key))
                return same;  // its witness said already
        }
        else
        {
            RequireExactWitness("string comparison");
            return SameUnits();
        }
        _s.Defs.Append($"(assert (=> (and {when.Smt} {same.Smt}) {sameLen.Smt}))\n");
        Val w = _s.Fresh("text_diff" + _textDiffs++, 32);
        Val wAt = _s.Binary("bvmul", _s.Resize(w, 64, false), Smt.Const(2, 64));
        Val dx = LoadMem(ImmutableDictionary<int, string>.Empty, new(x.Mem, _s.Binary("bvadd", x.Start, wAt)), 2);
        Val dy = LoadMem(ImmutableDictionary<int, string>.Empty, new(y.Mem, _s.Binary("bvadd", y.Start, wAt)), 2);
        _s.Defs.Append($"(assert (=> (and {when.Smt} (not {same.Smt})) (or (not {sameLen.Smt}) (and (bvult {w.Smt} {x.Length.Smt}) (not (= {dx.Smt} {dy.Smt}))))))\n");
        return same;

        Cond SameUnits()
        {
            // Slices made before a predicate have the same bytes inside
            // and outside it. Reuse the exact comparison in either order.
            if (_sliceComparisons.TryGetValue((x, y), out var known) || _sliceComparisons.TryGetValue((y, x), out known))
                return known;
            // A fresh region can hold exactly the same text as an earlier
            // construction. Check every UTF-16 unit, including the witness
            // where a later comparison claims the two texts differ.
            // Inside a predicate, mark this independent declaration for OverIndex.
            string q = _indices.Count == 0 ? $"fa{_forAlls++}" : $"slice{_sliceComparisons.Count}";
            string Unit(SpanV sp)
            {
                string offset = $"(bvadd {sp.Start.Smt} (bvshl ((_ zero_extend 32) {q}) (_ bv1 64)))";
                string fn = MemoryVersion(mem, sp.Mem);
                return $"(concat ({fn} (bvadd {offset} (_ bv1 64))) ({fn} {offset}))";
            }
            _s.Defs.Append($"(define-fun each_{q} (({q} (_ BitVec 32))) Bool (=> (bvult {q} {x.Length.Smt}) (= {Unit(x)} {Unit(y)})))\n");
            string real = $"(forall (({q} (_ BitVec 32))) (each_{q} {q}))";
            var result = _s.And(sameLen, RegisterQuantifier(q, ZeroIndex, x.Length, false, real));
            if (_indices.Count == 0 && _encodedSources.Count != 0)
            {
                MatchEncodedComparison(x, y, result);
                MatchEncodedComparison(y, x, result);
            }
            return _sliceComparisons[(x, y)] = result;
        }
    }

    // A whole string's id: its own, a literal's, or the one it was stored
    // with (a made one); null for part of one.
    Val? IdOfText(SpanV sp)
        => sp.Id ?? StringIdOf(new("string", 0, null, Span: sp));

    // Preserve fixed punctuation in short interpolated/concatenated inputs
    // so a parser need not explore every branch for each literal character.
    readonly Dictionary<int, char?[]> _constantUnits = [];

    char? ConstantUnit(SpanV span, ulong index)
    {
        if (span.Start.K is not ulong start || start % 2 != 0 || index >= span.Length.K) return null;
        ulong at = start / 2 + index;
        if (_texts.TryGetValue(span.Mem, out var literal) && at < (ulong)literal.Length)
            return literal[(int)at];
        return _constantUnits.TryGetValue(span.Mem, out var units) && at < (ulong)units.Length ? units[(int)at] : null;
    }

    readonly Dictionary<SpanV, Val> _concatSuffix = new(ReferenceEqualityComparer.Instance);

    // A string made of others, one after another (null as empty): memory of
    // its own, read from theirs. (.NET throws OutOfMemoryException past its
    // longest string: reported.)
    Val Concat(Val[] parts, State st, Frame f, int pc, bool interpolation = false)
    {
        // Even an empty operand can allocate on zerocore.
        Allocates(st, "calls System.String::Concat", f, pc);
        // As .NET: with every other part null or empty, the one string that
        // isn't (never null itself) is the result; all of them, "".
        bool Empty(Val p) => p.IsNullLiteral || p.Span is { ElemBytes: 2 } e && e.Length.K == 0 && p.Null is not { K: not false };
        var rest = parts.Where(p => !Empty(p)).ToList();
        if (rest.Count == 0)
            return LiteralString("");
        if (!interpolation && rest.Count == 1 && Smt.NullOf(rest[0]).K == false && ItselfOrEmpty(rest[0]) is { } itself)
            return itself;
        Val total = Smt.Const(0, 64);
        string body = "#x00";
        var pieces = new List<(Val End, SpanV Text, Cond Null)>();
        foreach (Val p in parts)
        {
            if (p.IsNullLiteral)
                continue;
            SpanV t = p.Span is { ElemBytes: 2 } sp && _stringMem.Contains(sp.Mem) ? sp : throw new Unsupported("string.Concat of something not a string");
            Cond isNull = Smt.NullOf(p);
            Val len = _s.Ite(isNull, Smt.Const(0, 64), _s.Resize(t.Length, 64, false));
            Val end = _s.Binary("bvadd", total, _s.Binary("bvmul", len, Smt.Const(2, 64)));
            pieces.Add((end, t, isNull));
            total = end;
        }
        // From the last piece back: each byte from the piece it falls in.
        for (int k = pieces.Count - 1; k >= 0; k--)
        {
            Val from = k == 0 ? Smt.Const(0, 64) : pieces[k - 1].End;
            string fn = _constantMem[pieces[k].Text.Mem];
            body = $"(ite (bvult a {pieces[k].End.Smt}) ({fn} (bvadd {pieces[k].Text.Start.Smt} (bvsub a {from.Smt}))) {body})";
        }
        Val chars = _s.Binary("bvlshr", total, Smt.Const(1, 64));
        // OutOfMemoryException past .NET's longest string: reported, as a
        // too long array is, then the path goes on below it.
        // (On a 16-bit target, the most a string's bytes can be is less.)
        ulong most = StorageLimits.ConcatLimit(nativeWidth);
        Cond fits = _s.Compare("bvule", chars, Smt.Const(most, 64));
        StringThrows(st, fits, "makes a string longer than .NET allows", f, pc);
        _regions.Add(new("a string made", total));
        int region = _regions.Count - 1;
        _constantMem[region] = _s.MemFn(body);
        _stringMem.Add(region);
        if (chars.K is > 0 and <= 64 && pieces.All(p => p.End.K != null))
        {
            var units = new char?[chars.K.Value];
            ulong first = 0;
            foreach (var piece in pieces)
            {
                ulong end = piece.End.K!.Value / 2;
                for (ulong k = first; k < end; k++) units[k] = ConstantUnit(piece.Text, k - first);
                first = end;
            }
            _constantUnits.Add(region, units);
        }
        if (_textOffsets.Count != 0)
            for (int k = 0; k < pieces.Count; k++)
            {
                ulong? from = k == 0 ? 0 : pieces[k - 1].End.K;
                if (from == null) break;
                if (_textOffsets.ContainsKey(pieces[k].Text.Mem))
                    TextOffsets(region, pieces[k].Text, (uint)(from.Value / 2));
            }
        var joined = new SpanV(region, Smt.Const(0, 64), _s.Resize(chars, 32, false), 2);
        if (_indices.Count == 0 && pieces.Any(p => _encodedSources.ContainsKey(p.Text)))
            _encodedJoins[joined] = pieces.Select(p => (p.Text, p.Null)).ToArray();
        _concatSuffix.Add(joined, rest[^1]);
        return MadeString(joined, st.Path);
    }

    // The string itself, as .NET returns it for s.Substring(0) or s + "":
    // but string.Empty when it is empty (an empty string object may be
    // another than ""). Null when it has no id (then a new string).
    Val? ItselfOrEmpty(Val v)
    {
        if (v.Span is not { ElemBytes: 2 } sp || StringIdOf(v with { Null = null }) is not { } id)
            return null;
        if (sp.Length.K is ulong n)
            return n == 0 ? LiteralString("") : v with { Null = null };
        Val empty = StringIdOf(LiteralString(""))!;
        return StringOf(_s.Ite(_s.Compare("=", sp.Length, Smt.Const(0, 32)), empty, id)) with { Null = null };
    }

    // A span's own members, as .NET defines them: modelled, not read from
    // zerocore's Span<T>.
    bool SpanMember(Callee callee, string name, string[] typeArgs, State st, Frame f, int pc)
    {
        var stack = st.Stack;
        Val Pop() { Val v = stack[^1]; stack.RemoveAt(stack.Count - 1); return v; }
        // .NET 11 lowers int?[].Min() and Max() to this conversion.
        // Use the logical stride only here, never for sizeof or raw access.
        if (typeArgs is [NullableInt] && !callee.HasThis
            && callee.Key == "System.ReadOnlySpan`1::op_Implicit(!0[])System.ReadOnlySpan`1<!0>")
        {
            RequireFrameworkMember(callee);
            stack.Add(SpanOfArray(st, Pop(), null, null, ArraySlot(NullableInt).ElemBytes, f, pc));
            return true;
        }
        int elem = SpanItemBytes(typeArgs[0]);
        // References can be copied. Nothing else reads or writes them here.
        if (ReferenceItem(typeArgs[0]) && name is not (".ctor" or "get_Empty" or "get_Length" or "get_IsEmpty" or "Slice" or "CopyTo" or "op_Implicit"))
            throw new Unsupported($"{name} on a span of {TypeShort(typeArgs[0])}");
        var args = new Val[callee.Sig.ParameterTypes.Length];
        for (int i = args.Length - 1; i >= 0; i--) args[i] = Pop();
        // Made of an array (all of it, or a range of it): stored where its
        // address says (a local's or an argument's).
        if (name == ".ctor" && callee.HasThis)
        {
            Val at = Pop();
            if (at.Held is not HeldV into || args.Length is not (1 or 3) || !callee.Sig.ParameterTypes[0].EndsWith("[]", StringComparison.Ordinal))
                throw new Unsupported("Span member .ctor of something not an array");
            Val made = SpanOfArray(st, args[0], args.Length == 3 ? args[1] : null, args.Length == 3 ? args[2] : null, elem, f, pc);
            if (into.IsArg) st.Args[into.Index] = made; else st.Locals[into.Index] = made;
            return true;
        }
        if (name == "get_Empty")
        {
            stack.Add(EmptySpan(elem));
            return true;
        }
        SpanV? span;
        // A span of an array that may be null (see op_Implicit below): its
        // slices are too.
        Cond spanNull = Cond.False;
        if (callee.HasThis)
        {
            Val self = Pop();
            Val of = self.Held is HeldV h ? (h.IsArg ? st.Args[h.Index] : st.Locals[h.Index]) : self;
            span = of.Span;
            spanNull = Smt.NullOf(of);
        }
        else if (args.Length == 1 && args[0].IsNullLiteral)
            span = new(EmptyRegion(), Smt.Const(0, 64), Smt.Const(0, 32), elem);  // (Span<T>)(T[])null
        else
            span = args.Length == 1 ? args[0].Span : null;
        if (span is null)
            throw new Unsupported($"Span member {name} on something not a span");
        Val ElemOffset(Val index) => Wrap(_s.Binary("bvadd", span.Start, _s.Binary("bvmul", _s.Resize(index, 64, false), Smt.Const((ulong)elem, 64))));
        switch (name)
        {
            case "get_Length":
                stack.Add(span.Length);
                return true;
            case "get_IsEmpty":
                stack.Add(_s.FromCond(_s.Compare("=", span.Length, Smt.Const(0, 32))));
                return true;
            case "get_Item":
                Oblige(st, _s.Compare("bvult", args[0], span.Length), "indexes a span out of range", f.Method, pc);
                stack.Add(new("ref", 0, null, Ref: new(span.Mem, ElemOffset(args[0]))));
                return true;
            case "Slice" when args.Length == 1:
                Oblige(st, _s.Compare("bvule", args[0], span.Length), "slices a span out of range", f.Method, pc);
                stack.Add(new("span", 0, null, Span: new(span.Mem, ElemOffset(args[0]), _s.Binary("bvsub", span.Length, args[0]), elem), Null: spanNull.K == false ? null : spanNull));
                return true;
            case "Slice" when args.Length == 2:
            {
                Val end = _s.Binary("bvadd", _s.Resize(args[0], 64, false), _s.Resize(args[1], 64, false));
                Oblige(st, _s.Compare("bvule", end, _s.Resize(span.Length, 64, false)), "slices a span out of range", f.Method, pc);
                stack.Add(new("span", 0, null, Span: new(span.Mem, ElemOffset(args[0]), args[1], elem), Null: spanNull.K == false ? null : spanNull));
                return true;
            }
            case "Fill" when args.Length == 1:
            {
                Val bits = StoreBits(args[0], elem);
                var bytes = Enumerable.Range(0, elem).Select(i => StoreByte(bits, i).Smt).ToList();
                WriteSpan(st, span, f.Method, pc, rel => ByteOfElement(bytes, rel));
                return true;
            }
            case "Clear" when args.Length == 0:
                WriteSpan(st, span, f.Method, pc, _ => "(_ bv0 8)");
                return true;
            case "CopyTo" when args.Length == 1 && args[0].Span is { } to:
                Oblige(st, _s.Compare("bvule", span.Length, to.Length), "copies a span to a shorter one", f.Method, pc);
                st.Path = _s.And(st.Path, _s.Compare("bvule", span.Length, to.Length));
                CopySpan(st, span, to, Cond.True, f.Method, pc);
                return true;
            case "TryCopyTo" when args.Length == 1 && args[0].Span is { } to:
            {
                Cond fits = _s.Compare("bvule", span.Length, to.Length);
                CopySpan(st, span, to, fits, f.Method, pc);
                stack.Add(_s.FromCond(fits));
                return true;
            }
            case "ToArray" when args.Length == 0:
                // Native memory and byte views of wider array elements
                // can both give spans longer than Array.MaxLength.
                Region backing = _regions[span.Mem];
                if (backing.ArrayOf is null || span.ElemBytes < backing.ElemBytes)
                {
                    Cond fits = _s.Compare("bvule", span.Length, Smt.Const((ulong)Array.MaxLength, 32));
                    Oblige(st, fits, "copies a span longer than .NET's longest array", f.Method, pc);
                    st.Path = _s.And(st.Path, fits);
                }
                if (f.NoAlloc)
                    Allocates(st, "new array from ToArray", f, pc, _s.Not(_s.NonZero(span.Length)));
                CheckPayload(st, span.Length, span.ElemBytes, f.Method, pc);
                stack.Add(ArrayOfSpan(st, span, typeArgs[0]));
                // Copying needs the source until the destination exists.
                UseSpan(st, span, f.Method, pc);
                return true;
            case "op_Implicit" when callee.Sig.ParameterTypes[0].StartsWith("System.Span`1", StringComparison.Ordinal):
                stack.Add(args[0]);
                return true;
            case "op_Implicit" when callee.Sig.ParameterTypes[0].EndsWith("[]", StringComparison.Ordinal):
            {
                // A null array makes an empty span. Its memory is still the
                // array's, so the span keeps the null condition: a ref taken
                // from it (GetReference) is refused while it may be null.
                Cond isNull = Smt.NullOf(args[0]);
                if (isNull.K != true) ReadArrayLength(st, args[0], f, pc, isNull);
                stack.Add(isNull.K == false ? args[0] with { Smt = "span", Null = null } : new("span", 0, null,
                    Span: new(span.Mem, span.Start, _s.Ite(isNull, Smt.Const(0, 32), span.Length), elem), Null: isNull));
                return true;
            }
        }
        throw new Unsupported("Span member " + name);
    }

    // Unsafe's members: ref arithmetic and unaligned access. Nothing checks
    // them at run time; every load and store through the ref they make is
    // checked here.
    bool UnsafeMember(Callee callee, string name, string[] methodArgs, State st, Frame f, int pc)
    {
        if (name is not ("AsRef" or "AreSame") && methodArgs.Any(FrameworkTime))
            throw new Unsupported($"Unsafe.{name} requires the physical layout of a time value");
        var stack = st.Stack;
        Val Pop() { Val v = stack[^1]; stack.RemoveAt(stack.Count - 1); return v; }
        var types = callee.Sig.ParameterTypes;
        Val Offset(Val v, string type) => _s.Resize(v, 64, type != "UIntPtr" && type != "UInt32");
        RefV RefOf(Val v)
        {
            RefV r = v.Ref ?? throw new Unsupported($"Unsafe.{name} on something not a ref");
            // Into an object's or struct's fields: their offsets here aren't
            // the target's, so arithmetic or another type over them is.
            if (name is not ("AsRef" or "AreSame") && _regions[r.Mem].Logical)
                throw new Unsupported($"Unsafe.{name} on a ref into an object's or struct's fields, laid out here as no target does");
            return r;
        }
        switch (name)
        {
            case "Add" or "Subtract" when types.Length == 2 && types[0].EndsWith('&'):
            {
                Val n = Offset(Pop(), types[1]);
                RefV at = RefOf(Pop());
                Val bytes = _s.Binary("bvmul", n, Smt.Const((ulong)SizeOf(methodArgs[0]), 64));
                stack.Add(new("ref", 0, null, Ref: new(at.Mem, Wrap(_s.Binary(name == "Add" ? "bvadd" : "bvsub", at.Offset, bytes)))));
                return true;
            }
            case "AddByteOffset" or "SubtractByteOffset" when types.Length == 2:
            {
                Val n = Offset(Pop(), types[1]);
                RefV at = RefOf(Pop());
                stack.Add(new("ref", 0, null, Ref: new(at.Mem, Wrap(_s.Binary(name == "AddByteOffset" ? "bvadd" : "bvsub", at.Offset, n)))));
                return true;
            }
            case "As" when types.Length == 1 && types[0].EndsWith('&'):
            case "AsRef" when types.Length == 1 && types[0].EndsWith('&'):
                stack.Add(new("ref", 0, null, Ref: RefOf(Pop())));
                return true;
            case "ReadUnaligned" when types[0] == "Byte&":
                stack.Add(Load(st, RefOf(Pop()), SlotOf(methodArgs[0]), f, pc));
                return true;
            case "WriteUnaligned" when types[0] == "Byte&":
            {
                Val v = Pop();
                Store(st, RefOf(Pop()), v, SizeOf(methodArgs[0]), f, pc, SlotOf(methodArgs[0]));
                return true;
            }
            case "SizeOf":
                stack.Add(Smt.Const((ulong)SizeOf(methodArgs[0]), 32));
                return true;
            case "AreSame":
            {
                RefV b = RefOf(Pop()), a = RefOf(Pop());
                if (a.Mem != b.Mem)
                    throw new Unsupported("Unsafe.AreSame on refs into different memory (they can be the same address)");
                stack.Add(_s.FromCond(_s.Compare("=", a.Offset, b.Offset)));
                return true;
            }
            case "ByteOffset":
            {
                RefV target = RefOf(Pop()), origin = RefOf(Pop());
                if (target.Mem != origin.Mem)
                    throw new Unsupported("Unsafe.ByteOffset between different memory");
                stack.Add(_s.Resize(_s.Binary("bvsub", target.Offset, origin.Offset), nativeWidth, true));
                return true;
            }
        }
        throw new Unsupported("Unsafe." + name);
    }

    // ------------------------------------------------------------ Z3

    // True once Check has found a counterexample, with every question answered.
    public bool Refuted { get; private set; }

    // Each problem Check found, with where it is (for --report msbuild).
    public readonly List<Finding> Found = new();

    const string SoftwareIntrinsicPath = "software path, IsSupported = false";

    // Both ordinary proofs and graph exploration need the constraints collected
    // during symbolic execution before asking the solver about any path.
    void ConstrainSymbolicInputs()
    {
        if (_shared.Count != 0) CheckSharedObjects();
        ConstrainMapExtrema();
        ConstrainTableCounts();
        ConstrainInputAnnotations();
        ConstrainSplitLiterals();
    }

    public string Check(Options options)
    {
        if (_shortInputs && (_groupSymbols.Count != 0 || Relies.Count != 0 || _assumes.Count != 0 || OpaqueAssumptions.Count != 0 ||
            _loopValues.Count != 0 || _loopMemory.Count != 0))
            throw new Unsupported("short input search requires execution from entry");
        // An incorrect seed or inner sum can invalidate the invariant
        // even when the abstract exit satisfies the spec. Try a concrete
        // false return before solving the window induction obligations.
        if (_windowWitnesses.Count != 0) SearchShortInputs();
        CheckStandardInputs(_self);
        ConstrainSymbolicInputs();
        if (_machine == null) return CheckObligations(options);
        // Force a single interpretation across the whole trace, even
        // when the ordinary finite graph could solve the edges separately.
        if (_machine is { Reach: true, InductiveStep: null } && OpaqueAssumptions.Count != 0)
            return "skipped: [Reachable] requires an opaque history replay";
        string result = CheckMachine(_machine, options);
        // A witness stops exploration. Safety is checked on a fresh machine.
        return result == ReachGoal ? "proved" : result;
    }

    // Comparing validators introduces a family of related string
    // functions even in a single feasibility check. Keep them as functions
    // instead of bit-blasting every pair of applications.
    bool TextMutation => _compareMutation && _frameworkText.Count > 0 && _stringInputs.Count > 1;

    // Enough strings for their pairwise comparisons to dominate a query.
    bool ManyStrings => _stringsOf.Count >= 16;

    // Only framework text results add the equalities this pass targets.
    // Expanding loop invariants here can cost minutes. Keep quantifiers
    // from string predicates such as IsNullOrWhiteSpace eligible.
    bool SimplifyTextResults => ManyStrings && _frameworkText.Count > 0 &&
        _loopValues.Count == 0 && _loopMemory.Count == 0 && !_s.MixedTheory && !_s.Nested;

    string CheckObligations(Options options)
    {
        if (_obligations.Count == 0)
            return "proved";
        _goalWork = 0;
        // An unknown answer leaves the obligation undecided and fails the check.
        int seconds = QueryRules.Timeout(int.TryParse(Environment.GetEnvironmentVariable("PROVE_TIMEOUT"), out int t), t);
        // Span arguments: their length and first bytes.
        string inputs = _machine != null ? _machine.ModelInputs : string.Join(" ", _inputs.Select(i => i.Name)
            .Concat(_inputOffsets.Values.Concat(_secondOffsets.Values).Select(v => v.Smt))
            .Concat(ListReadTerms())
            .Concat(MapReadTerms())
            .Concat(_loopValues.Select(i => i.Name))
            .Concat(_loopValues.Select(i => i.Path).Concat(_loopMemory.Select(i => i.Path))
                .Where(path => path.K is null).Select(path => path.Smt).Distinct())
            .Concat(_spanInputs.SelectMany(sp =>
            new[] { sp.Name + "_len" }.Concat(sp.Start is null ? [] : [sp.Start]).Concat(Enumerable.Range(0, 16).Select(k => SpanByte(sp, k)))))
            .Concat(_objectInputs.SelectMany(o => Enumerable.Range(0, o.Layout.Size).Select(k => $"({o.Name}_mem (_ bv{k} 64))")))
            .Concat(_choiceInputs.Select(c => c.Id))
            .Concat(_writerInputs.Values.Select(v => v.Smt))
            .Concat(_choiceParameters.Select(p => p.Value.Choice!.Id.Smt))
            .Concat(_stringInputs.SelectMany(n => new[] { n, $"(str_len {n})" }.Concat(Enumerable.Range(0, 2 * StringPreview).Select(k => $"(str_byte {n} (_ bv{k} 64))"))))
            .Concat(_frameworkText.Where(c => c.Key == EscapeData).Select(c => $"(str_len {c.Output.Span!.Id!.Smt})"))
            .Concat(_frameworkText.Where(c => c.Key is UpperInvariant or LowerInvariant)
                .Select(c => c.Input.Span?.Id?.Smt).OfType<string>().Distinct().Except(_stringInputs)
                .Select(id => $"(str_len {id})"))
            .Concat(_literalIds.Values.Select(v => v.Smt))
            .Concat(_shownObjects.SelectMany(r => Enumerable.Range(0, _regions[r].RequireLayout().Size).Select(k => $"(obj{r}_mem (_ bv{k} 64))")))
            .Concat(SharedModelTerms())
            .Concat(_nullInputs.Select(n => n + "_null")));
        // Quantifiers (Contract.ForAll) are first each a Boolean of their
        // own, held only by their instances and witness (QuantifierHints):
        // a weaker formula, so its unsat is the real one's, and bit-blasting
        // can decide it. A question that comes back otherwise is asked again
        // with the real quantifiers, which Z3's own solver takes.
        string defs = _s.Defs.ToString();
        bool global = false;
        var dependencies = _s.Quantifiers.Count == 0 ? null : QuantifierDependencies(defs, out global);
        string? hints = null;
        var all = Enumerable.Range(0, _obligations.Count);
        // A mutation retry only needs witnesses for the original failed
        // checks. Keep obligation indices stable for diagnostics and models.
        if (_loopPrefixSites is { } sites)
            all = all.Where(i => sites.Contains((_obligations[i].AtMethod, _obligations[i].AtPc, _obligations[i].What)) ||
                _removalTrial && _obligations[i].What == "returns false");
        var answers = all.ToDictionary(i => i, _ => (Answer: "unknown", Model: ""));
        // A history repeats the transition's checks at every command, and most
        // hold for simple reasons. Z3's default solver settles those much faster
        // than bit-blasting each one. Limit its work, not its time, so that
        // every machine leaves the same questions to the usual tactic.
        // Multi-field validation also generates many checks over shared
        // string functions. Rebuilding their pairwise congruence constraints
        // for each bit-blast dominates large batches. Reuse the incremental
        // solver first, with the same fallback for unanswered questions.
        bool stringBatch = ManyStrings && answers.Count >= 8;
        bool quick = (_machine != null || stringBatch) && dependencies == null && !_s.MixedTheory && !_s.Nested;
        if (quick)
        {
            // A reachability goal is the one question meant to have an
            // answer. Asked after the safety checks in the same solver it
            // inherits their search state and can use several times the
            // work it needs alone, enough to pass the limit. Ask it apart.
            var goals = all.Where(i => _obligations[i].What == ReachGoal).ToList();
            answers = Ask(defs, all.Except(goals), "(check-sat)", seconds, inputs, out var error, work: QuickWork);
            if (error != null) return error;
            if (goals.Count != 0)
            {
                long before = _solver.Work;
                var reached = Ask(defs, goals, "(check-sat)", seconds, inputs, out error, work: QuickWork);
                if (error != null) return error;
                _goalWork += _solver.Work - before;
                foreach (var a in reached) answers[a.Key] = a.Value;
            }
        }
        if (_listCases is { HasWrites: true } cases && dependencies == null && !_s.MixedTheory && !_s.Nested &&
            _s.Products is { HasProducts: true } arithmetic)
        {
            var returns = all.Where(i => _obligations[i].What == "returns false").ToList();
            if (returns.Count > 0 && ListProofs(cases, arithmetic, defs, returns, seconds, inputs, answers) is string error)
                return error;
        }
        // Keep only unsat, as for local instances. The usual tactic still
        // finds every counterexample and settles what depends on arithmetic.
        if (_machine == null && dependencies == null && !_s.MixedTheory && !_s.Nested && _s.Products is { HasProducts: true } query)
        {
            var open = all.Where(i => answers[i].Answer is not ("unsat" or "sat"));
            // An array write may require solving index equalities before
            // equal products become apparent. Keep exact offsets in this pass.
            int work = _loopValues.Count > 0 && _s.HasWideProducts && query.TryCoarse
                ? ProductQuery.CoarseWork : query.Work;
            var products = Ask(query.Abstract(defs), open, ProductQuery.Check, seconds, inputs, out var error, work: work);
            if (error != null) return error;
            foreach (var (i, result) in products)
                if (QueryPlan.KeepLocal(result.Answer)) answers[i] = result;
            // When equality depends only on congruence, even the sums and
            // differences need no arithmetic. Retry hard comparisons only.
            var retry = products.Where(p => p.Value.Answer == "unknown").Select(p => p.Key).ToList();
            if (retry.Count > 0 && query.TryCoarse)
            {
                var coarse = Ask(query.Abstract(defs, coarse: true), retry, ProductQuery.CoarseCheck,
                    seconds, inputs, out error, work: ProductQuery.CoarseWork);
                if (error != null) return error;
                foreach (var (i, result) in coarse)
                    if (QueryPlan.KeepLocal(result.Answer)) answers[i] = result;
            }
        }
        // Normalizing polynomials and reasoning about the size of a
        // remainder can settle what bit-blasting its circuit cannot.
        // Limit the work, and leave every other answer to the usual tactic.
        if (_machine == null && !_s.MixedTheory && !_s.Nested && !_shortInputs && _s.HasVariableOperations)
        {
            var open = all.Where(i => answers[i].Answer is not ("unsat" or "sat")).ToList();
            if (open.Count > 0)
            {
                var exact = Ask(_s.WithProductFacts(defs), open, ExactArithmetic, seconds, inputs, out var error, work: ExactWork);
                if (error != null) return error;
                foreach (var (i, result) in exact)
                    if (QueryPlan.KeepLocal(result.Answer)) answers[i] = result;
            }
        }
        // Two searches can agree for any consistent ordering. Keep the
        // real field values and aliases, abstract the arithmetic on them.
        if (_recordScans > 1 && dependencies == null && !_s.MixedTheory && !_s.Nested &&
            _s.Products is { HasOrder: true } sums)
        {
            var comparisons = all.Where(i => _obligations[i].What == "returns false" && answers[i].Answer == "unknown").ToList();
            if (comparisons.Count > 0)
            {
                var trial = Ask(sums.Abstract(defs, coarse: true), comparisons, ProductQuery.Check,
                    seconds, inputs, out var error, work: 2_000_000);
                if (error != null) return error;
                foreach (var (i, result) in trial)
                    if (QueryPlan.KeepLocal(result.Answer)) answers[i] = result;
            }
        }
        if (_machine == null && dependencies == null && !_s.Nested && RatioQuery(defs) is { } ratios)
        {
            var trial = Ask(ratios, all, "(check-sat)", Math.Min(seconds, 1), inputs, out var error, work: QuickWork);
            if (error != null) return error;
            foreach (var (i, result) in trial)
                if (QueryPlan.KeepLocal(result.Answer)) answers[i] = result;
        }
        // Decimal folds can expand each quantified hint into hundreds of
        // terms. Try the first scan's safety checks in isolation. A real
        // counterexample suffices, but never accept a proof from this subset.
        bool unitMapExample = false;
        if (_nestedDecimalScan is string scan && _foldNames.Count == 0 && _sumTotals.Count == 0)
        {
            var guards = all.Where(i => _obligations[i].StopsScan == scan && _obligations[i].What != NestedFoldLimit);
            var trial = Ask(QuantifiedDefinitions(defs), guards, "(check-sat)", Math.Min(seconds, 1), inputs, out var error);
            if (error != null) return error;
            var failures = trial.Where(p => p.Value.Answer == "sat").ToDictionary();
            if (failures.Count == 0 && _mappedProbes.Count != 0)
            {
                var results = all.Where(i => _obligations[i].What == "returns false");
                var probe = Ask(UnitMapInputs(QuantifiedDefinitions(defs)), results, "(check-sat)",
                    Math.Min(seconds, 1), inputs, out error);
                if (error != null) return error;
                failures = probe.Where(p => p.Value.Answer == "sat").ToDictionary();
                unitMapExample = failures.Count > 0;
            }
            if (failures.Count > 0)
            {
                answers = failures;
                dependencies = null;
            }
        }
        if (_shortInputs)
        {
            // Ask the actual quantified questions directly. A weakened
            // instance set cannot establish a counterexample. Keep safety
            // obligations too, so a false return cannot hide another failure.
            defs = QuantifiedDefinitions(defs);
            answers = Ask(defs, all, "(check-sat)", 1, inputs, out var error);
            if (error != null) return error;
            // A concrete square also witnesses a bad index in either
            // scan, even when the failing read prevents a normal return.
            bool Witness(string what) => ExactFailure(what) ||
                _gridSide != 0 && what == "reads a grid out of range";
            if (answers.Any(a => a.Value.Answer != "unsat" &&
                (a.Value.Answer != "sat" || !Witness(_obligations[a.Key].What))))
                throw new Unsupported("inconclusive short input search");
            dependencies = null;
        }
        else if (_mutationTrial && (_compareMutation || _mutation != null) && !quick && !_s.Nested &&
            !options.MutateContracts && MutationWitness(defs, inputs, all, seconds) is { } earlyFailure)
        {
            answers = earlyFailure;
            dependencies = null;
        }
        else if ((_pairIndices.Count > 0 || ComparesItems) && dependencies != null && !_s.MixedTheory)
        {
            // Like local instances, this pass only discharges unsat.
            // Confirm every other answer with the original definitions.
            string trial = PairDefinitions(defs, out var lifted);
            // Two neighbors of a single middle position need both sets of
            // pair instances in the same query. Leave time for that pass.
            int cap = _tailIndices != 0 || ComparesItems ? 3 : 1;
            var local = Ask(trial, all, InstanceCheck, SolverRules.FirstPass(seconds, cap, true),
                inputs, out var error, dependencies, pairs: lifted);
            if (error != null) return error;
            foreach (var (i, result) in local)
                if (QueryPlan.KeepLocal(result.Answer)) answers[i] = result;
        }
        else if (!_s.Nested && (quick || !answers.Values.Any(a => a.Answer == "sat")))
        {
            // Local instances are a weaker question. Keep only unsat, and
            // retry everything else with the usual shared hints and models.
            bool loop = _loopValues.Count > 0 && _nestedDecimalScan == null;
            var pending = all.Where(i => !QueryPlan.KeepLocal(answers[i].Answer)).ToList();
            // First leave quantified callee predicates as unconstrained
            // Booleans. Only unsat transfers from this weaker question.
            // A witness or an unknown still needs the complete search.
            if (_calleeQuantifiers.Count != 0 && pending.Count != 0)
            {
                var callerHints = _s.QuantifierHints(omit: _calleeQuantifiers);
                // Share the solver's work when no obligation can fail.
                // A satisfiable disjunction cannot tell us which one failed.
                var failures = pending.Select(i => _obligations[i]).Select(o => $"(and {o.Path.Smt} (not {o.Prop.Smt}))");
                if (pending.Count > 1 && JointlyImpossible(failures, 1000, callerHints, defs))
                {
                    foreach (int i in pending) answers[i] = ("unsat", "");
                    pending.Clear();
                }
                else
                {
                    var trial = Ask(defs + callerHints, pending, "(check-sat)", 1, "", out var error);
                    if (error != null) return error;
                    foreach (var (i, result) in trial)
                        if (QueryPlan.KeepLocal(result.Answer)) answers[i] = result;
                    pending.RemoveAll(i => QueryPlan.KeepLocal(answers[i].Answer));
                }
            }
            if (pending.Count > 0 && loop && !_s.MixedTheory && _s.HasVariableDivisions && dependencies != null)
            {
                var trial = Ask(_s.AbstractDivisions(defs), pending, InstanceCheck,
                    SolverRules.FirstPass(seconds, 2, true), inputs, out var error, dependencies, Instances.Accesses);
                if (error != null) return error;
                foreach (var (i, result) in trial)
                    if (QueryPlan.KeepLocal(result.Answer)) answers[i] = result;
                pending.RemoveAll(i => QueryPlan.KeepLocal(answers[i].Answer));
            }
            if ((loop || _s.HasWideProducts) && !_s.MixedTheory && !quick && pending.Count > 0 &&
                _s.AbstractArithmetic(defs, _sortedSnapshots.Count != 0) is string abstracted)
            {
                // Exact products and remainders interpret these functions.
                // Only unsat transfers. Retry every other result with exact
                // arithmetic before reporting a failure or a counterexample.
                // Give ordered products and repeated block offsets time
                // to use their bounds before bit-blasting multiplication.
                int cap = _columns.Count != 0 || _sortedSnapshots.Count != 0 ? 30
                    : _s.BoundWideProducts ? 12 : _repeatedCopy ? 10 : 1;
                var trial = Ask(abstracted, pending, InstanceCheck, SolverRules.FirstPass(seconds, cap, true),
                    inputs, out var error, dependencies, Instances.All);
                if (error != null) return error;
                foreach (var (i, result) in trial)
                    if (QueryPlan.KeepLocal(result.Answer)) answers[i] = result;
                pending.RemoveAll(i => QueryPlan.KeepLocal(answers[i].Answer));
                // A score formula can disagree with the spec even if the
                // implementation maintains its own maximum correctly.
                if (_s.BoundWideProducts && QueueReplay is { } scoreReplay &&
                    pending.Any(i => trial[i].Answer == "sat" && _obligations[i].What == "returns false") &&
                    ConfirmInferredFailure(scoreReplay) is { } failure)
                    throw new ShortInputWitness(failure.Proof, failure.Result);
                // A faulty update can break induction while the inferred
                // exit still implies the postcondition. Try the actual loop
                // on short arrays before expanding variable products.
                if (_pairExtremum != null && pending.Any(i => _obligations[i].What.StartsWith(
                    "inferred loop invariant", StringComparison.Ordinal))) SearchShortInputs();
            }
            if (pending.Count > 0 && !quick && SolverRules.LocalInstances(_s.TryLocalInstances(loop || HasTextIndices) || _nestedDecimalScan != null,
                _quantifiedStringStore, _s.SumIndices.Count, _s.ArrayIndices.Count, _foldNames.Count))
            {
                // For an edited string the local query contains the source
                // positions of the result witness. Give those instances time
                // before the much larger general quantifier search.
                int budget = _shiftedReads.Count == 0 ? QueryPlan.LocalSeconds(seconds)
                    : SolverRules.FirstPass(seconds, 30, true);
                var local = Ask(defs, pending, loop ? InstanceCheck : "(check-sat)", budget, inputs, out var error, dependencies);
                if (error != null) return error;
                foreach (var answer in local) answers[answer.Key] = answer.Value;
                // A disagreement between schedules often takes just two
                // items. Try a concrete replay before multiplying the
                // quantified instances of both loops. Only a real failure
                // can replace the original check.
                if (_orderedSchedules > 1 && QueueReplay is { } replay && pending.Any(i =>
                    answers[i].Answer == "sat" && _obligations[i].What is "returns false" or "inferred loop invariant fails on exit") &&
                    ConfirmInferredFailure(replay) is { } failure)
                    throw new ShortInputWitness(failure.Proof, failure.Result);
                // Retry open scalar checks at actual access indices. An
                // equivalence can also need witnesses in both directions.
                if (loop && dependencies != null)
                {
                    var retry = all.Where(i =>
                    {
                        if (QueryPlan.KeepLocal(answers[i].Answer)) return false;
                        var o = _obligations[i];
                        var path = dependencies(o.Path.Smt);
                        var goals = dependencies(o.Prop.Smt);
                        goals.ExceptWith(path);
                        return goals.Count == 0 && path.Count > 0 ||
                            goals.Count > 1 && goals.Count + path.Count <= MaxPairedQuantifiers;
                    }).ToList();
                    // Expanding every predicate at every witness can swamp
                    // even a small loop. Try fewer instances first, keeping
                    // only unsat, then retry with the full set as before.
                    // A scalar update often needs just the array indices it reads.
                    // Try those before adding a witness per predicate. This is
                    // still a weakening, so only an unsat result can discharge it.
                    foreach (var mode in new[] { Instances.Accesses, Instances.Focused, Instances.All })
                    {
                        if (retry.Count == 0) break;
                        var batch = retry;
                        if (mode == Instances.Accesses)
                        {
                            if (_s.Quantifiers.Count < MaxPairedQuantifiers && !_s.HasVariableDivisions) continue;
                            batch = retry.Where(i => dependencies(_obligations[i].Prop.Smt).Count == 0).ToList();
                            if (batch.Count == 0) continue;
                        }
                        if (mode == Instances.Focused)
                        {
                            if (_s.WitnessIndices.Count == 0) continue;
                            batch = retry.Where(i => dependencies(_obligations[i].Path.Smt).Count
                                is > 1 and <= MaxPairedQuantifiers).ToList();
                            if (batch.Count == 0) continue;
                        }
                        var instances = Ask(defs, batch, InstanceCheck, budget, inputs, out error, dependencies, mode);
                        if (error != null) return error;
                        foreach (var a in instances) answers[a.Key] = a.Value;
                        retry.RemoveAll(i => QueryPlan.KeepLocal(answers[i].Answer));
                    }
                }
            }
            var remaining = all.Where(i => !QueryPlan.KeepLocal(answers[i].Answer) && !(quick && answers[i].Answer == "sat")).ToList();
            // Bit-blasting compares every pair of strings. Substitute the
            // equalities first. This only discharges unsat, and the usual
            // tactic still finds every counterexample.
            if (_machine == null && stringBatch && SimplifyTextResults && remaining.Count > 0)
            {
                var trial = Ask(QuantifiedDefinitions(defs), remaining, ProductQuery.Check,
                    SolverRules.FirstPass(seconds, 30, true), inputs, out var error);
                if (error != null) return error;
                foreach (var (i, result) in trial)
                    if (QueryPlan.KeepLocal(result.Answer)) answers[i] = result;
                remaining.RemoveAll(i => QueryPlan.KeepLocal(answers[i].Answer));
            }
            if (remaining.Count > 0)
            {
                // A bad recurrence breaks induction. A wrong comparison
                // after the scan can instead fail only at the return.
                // Replay from entry before a large quantified retry.
                if ((_hasRollingPrefix || _hasVariableWindow || _orderedReduction || _removals.Count != 0) &&
                    (_orderedReduction ? QueueReplay : ShortInputRun) is { } run && remaining.Any(i =>
                    _obligations[i].What.StartsWith("inferred loop invariant", StringComparison.Ordinal) ||
                    (_hasRollingPrefix || _orderedReduction || _removals.Count != 0) && _obligations[i].What == "returns false") &&
                    ConfirmInferredFailure(run) is { } witness)
                    throw new ShortInputWitness(witness.Proof, witness.Result);
                // A failed local instance is only a hint. Try to reach a
                // false return from entry before expanding the shared hints.
                if (_inferredOrderState.Count != 0 && remaining.Any(i => _obligations[i].What == "returns false"))
                    SearchShortInputs();
                // Share large sets of instances across push/pop. Simplify
                // integer operands before expanding a floating-point division.
                // For nested induction, solve equalities before products.
                // Share string constraints and the large Unicode scalar
                // category table even across small validation batches.
                // Keep loop induction on its existing tactics.
                bool validation = (stringBatch || _hasScalarTable || _mutationTrial && _parses.Count > 0) && _s.Quantifiers.Count > 0 &&
                    _loopValues.Count == 0 && _loopMemory.Count == 0 && !_s.MixedTheory && !_s.Nested;
                // Successive decimal list maps repeat scale conversions at
                // each witness. Simplify before SMT expands the shared batch.
                bool mixedList = _s.MixedTheory && _listInputs.Count > 0 && _s.Quantifiers.Count > 1;
                string check = mixedList ? ProductQuery.Check
                    : _s.Quantifiers.Count >= 10 || validation || TextMutation ? "(check-sat)"
                    : _integerRatios.Count != 0 ? ProductQuery.Check
                    : HasNestedLoops && !_s.MixedTheory ? "(check-sat-using (then simplify solve-eqs smt))"
                    // Substitute fixed inputs before expanding exact IEEE operations.
                    : _ratioTests.Count >= 2 && dependencies == null ? ProductQuery.Check
                    : _s.CheckSat;
                hints = _s.QuantifierHints(witnessesOnly: _quantifiedStringStore);
                long before = _solver.Work;
                var shared = Ask(defs + hints, remaining, check, seconds, inputs, out var error);
                if (error != null) return error;
                if (remaining.Any(i => _obligations[i].What == ReachGoal)) _goalWork += _solver.Work - before;
                foreach (var a in shared) answers[a.Key] = a.Value;
            }
        }
        if (dependencies != null)
        {
            // A sat whose question reaches no quantifier's Boolean is the real
            // question's: kept. Only the others are asked again.
            bool Reaches(Obligation o) => dependencies(o.Path.Smt).Count > 0 || dependencies(o.Prop.Smt).Count > 0;
            var again = answers.Where(a => QueryPlan.Recheck(a.Value.Answer, global,
                !global && a.Value.Answer == "sat" && Reaches(_obligations[a.Key]))).Select(a => a.Key).ToList();
            if (again.Count > 0)
            {
                // A model for a guessed ordering at an arbitrary loop
                // head is not a program failure. Retry from entry using
                // counts before spending the full quantifier budget on it.
                if (_orderedReduction && again.Any(i => answers[i].Answer == "sat" &&
                    _obligations[i].What == "inferred loop invariant is not preserved"))
                    throw new Unsupported("queue order not established");
                // A bad threshold update can break induction even when
                // the proposed exit implies the right result. Replay the
                // original scan before expanding the nested predicates.
                if (_tailIndices != 0 && ShortInputRun is { } retry && again.Any(i =>
                    _obligations[i].What.StartsWith("inferred loop invariant", StringComparison.Ordinal)) &&
                    ConfirmInferredFailure(retry) is { } counterexample)
                    throw new ShortInputWitness(counterexample.Proof, counterexample.Result);
                // Before asking about a possible false return from an
                // arbitrary scan head, try the complete spec from entry.
                // Only a real counterexample can end the check here.
                if (_inferredOrderState.Count != 0 && again.Any(i => _obligations[i].What == "returns false"))
                    SearchShortInputs();
                string raw = defs, real = QuantifiedDefinitions(defs);
                if (_quantifiedStringStore) hints = _s.QuantifierHints();
                defs = real;
                string quantified = real + (hints ?? _s.QuantifierHints());
                // A small model can disprove a candidate before an expensive
                // quantified search. Never keep unsat from the restricted domain.
                string? TrySmall(List<int> sites, Dictionary<int, (string Answer, string Model)> results,
                    bool singleton = false)
                {
                    if (sites.Count == 0) return null;
                    string small = string.Concat(_inputArrays.Select(r =>
                        singleton ? $"(assert (= {_regions[r].ArrayLen!.Smt} (_ bv1 32)))\n"
                                  : $"(assert (bvule {_regions[r].ArrayLen!.Smt} (_ bv4 32)))\n"));
                    // At a fixed length the remaining bit-vector arithmetic
                    // can be lowered before SMT searches for a witness.
                    string check = !singleton ? "(check-sat)" : _s.MixedTheory
                        ? "(check-sat-using (then simplify propagate-values solve-eqs smt))"
                        : "(check-sat-using (then simplify propagate-values solve-eqs bit-blast smt))";
                    var trial = Ask(real + small, sites, check, 1, inputs, out var failed);
                    if (failed != null) return failed;
                    foreach (var (i, result) in trial)
                        if (result.Answer == "sat") results[i] = result;
                    return null;
                }
                // The confirming execution starts from entry, so it has no
                // abstract loop state. Prefer a printable input there too.
                bool earlyWitness = _inputArrays.Count != 0 &&
                    (_s.ExtremumIndices.Count > 0 || _inferredOrderState.Count > 0 || _loopPrefixSites != null && !_mutationTrial);
                if (earlyWitness)
                {
                    Dictionary<int, (string Answer, string Model)> witnesses = [];
                    if (TrySmall(again, witnesses) is { } failed) return failed;
                    foreach (var (index, result) in witnesses) answers[index] = result;
                    again.RemoveAll(witnesses.ContainsKey);
                }
                // Substituting equalities first can discharge a question that
                // stalls the default solver. Keep only unsat, as for local
                // instances. The full budget still covers every other answer.
                // Keep the original solver sequence for array proofs.
                // Even an inconclusive extra query can change the next
                // model or prevent Z3 finding a sorted-array witness.
                var stalled = _stringInputs.Count != 0 && _inputArrays.Count == 0
                    ? again.Where(i => answers[i].Answer == "unknown").ToList() : [];
                if (stalled.Count > 0)
                {
                    var solved = Ask(quantified, stalled, "(check-sat-using (then simplify propagate-values solve-eqs smt))",
                        SolverRules.FirstPass(seconds, 1, true), inputs, out var error);
                    if (error != null) return error;
                    foreach (var (i, result) in solved)
                        if (QueryPlan.KeepLocal(result.Answer)) answers[i] = result;
                    again.RemoveAll(i => QueryPlan.KeepLocal(answers[i].Answer));
                    // One character often shows that a claim about a whole
                    // string is wrong. Only sat transfers from this sample.
                    stalled.RemoveAll(i => QueryPlan.KeepLocal(answers[i].Answer));
                    if (stalled.Count > 0)
                    {
                        string single = string.Concat(_stringInputs.Select(n => $"(assert (= (str_len {n}) (_ bv1 32)))\n"));
                        // Substitute the fixed length before instantiating
                        // both copies of a mutated sequence predicate.
                        var sampled = Ask(real + single, stalled, _compareMutation ? ProductQuery.Check : "(check-sat)",
                            SolverRules.FirstPass(seconds, 1, true), inputs, out error);
                        if (error != null) return error;
                        foreach (var (i, result) in sampled)
                            if (result.Answer == "sat") answers[i] = result;
                        again.RemoveAll(i => sampled.TryGetValue(i, out var a) && a.Answer == "sat");
                    }
                }
                if (again.Count != 0 && FewItemDefinitions(raw) is { } few)
                {
                    var found = Ask(few, again, "(check-sat)", Math.Min(seconds, 2), inputs, out var error);
                    if (error != null) return error;
                    foreach (var (i, result) in found)
                        if (result.Answer == "sat") answers[i] = result;
                    again.RemoveAll(i => found.TryGetValue(i, out var a) && a.Answer == "sat");
                }
                // Adding or removing an item moves the others by one. Name the
                // places next to each witness. Only unsat counts here.
                if (again.Count != 0 && _s.ItemFunctions && !_s.Nested && _s.Quantifiers.Count <= MaxShiftedQuantifiers)
                {
                    var found = Ask(raw + (hints ?? _s.QuantifierHints()) + _s.ShiftedHints(), again, Smt.CheckInstances,
                        SolverRules.FirstPass(seconds, 3, true), inputs, out var error);
                    if (error == null)
                    {
                        foreach (var (i, result) in found)
                            if (QueryPlan.KeepLocal(result.Answer)) answers[i] = result;
                        again.RemoveAll(i => found.TryGetValue(i, out var a) && QueryPlan.KeepLocal(a.Answer));
                    }
                }
                // Quantifier instantiations from earlier questions can stall a
                // later one. Reserve the rest of its budget for a clean solver.
                int first = SolverProtocol.QuantifiedSeconds(seconds, again.Count);
                string? failure = null;
                var second = again.Count == 0 ? [] : Ask(quantified, again, "(check-sat)", first, inputs, out failure);
                if (failure is not null) return failure;
                if (first < seconds)
                    foreach (int i in again)
                    {
                        int retryBudget = QueryPlan.RetryBudget(second[i].Answer, seconds, first);
                        if (retryBudget == 0) continue;
                        var isolated = Ask(quantified, [i], "(check-sat)", retryBudget, inputs, out failure);
                        if (failure is not null) return failure;
                        second[i] = isolated[i];
                    }
                if (_loopValues.Count != 0 && _inputArrays.Count != 0)
                {
                    List<int> OpenSites() => again.Where(i => second[i].Answer == "unknown").ToList();
                    if (!earlyWitness && TrySmall(OpenSites(), second) is { } error) return error;
                    // Fixing the length lets solve-eqs eliminate symbolic array
                    // boundaries that remain even with a small upper bound.
                    // Keep the original loop state and accept only sat.
                    if (_inputArrays.Count == 1 && TrySmall(OpenSites(), second, singleton: true) is { } failed)
                        return failed;
                }
                // Round 2's answer is the one for these: round 1's sat may be
                // an artifact of its weaker question (a quantifier's Boolean
                // held only at a few indices), so it is no counterexample.
                foreach (var a in second)
                    answers[a.Key] = a.Value;
            }
        }
        if (_itemChecks.Count != 0) RejectItemFacts(answers);
        string? smallInputs = Environment.GetEnvironmentVariable("DOTNETPROVE_SMALL_INPUTS");
        if (_machine != null && smallInputs == null || EvidenceRules.PreferSmall(smallInputs != null, smallInputs == "1", _comparisons != null, _concurrent != null))
            PreferSmallInputs(inputs, answers);
        var problems = new List<string>();
        bool sat = false;
        bool unconfirmedGoal = false;
        string? confirmedGoal = null;
        int witnessRetries = 3;
        string? uncertain = null;
        var reachesText = _resourceIds.Count > 0 && answers.Values.Any(a => a.Answer == "sat")
            ? QuestionReach(QuantifiedDefinitions(defs), _resourceIds) : null;
        var reachesFold = _foldNames.Count > 0 && answers.Values.Any(a => a.Answer == "sat")
            ? QuestionReach(defs, _foldNames) : null;
        var reachesSum = _sumTotals.Count > 0 && answers.Values.Any(a => a.Answer == "sat")
            ? QuestionReach(defs, _sumTotals.Concat(_s.SumIndices)) : null;
        var reachesIndexScan = _inferredIndexState.Count > 0 && answers.Values.Any(a => a.Answer == "sat")
            ? QuestionReach(defs, _inferredIndexState) : null;
        var reachesRowIdentity = _rowIdentities.Count > 0 && answers.Values.Any(a => a.Answer == "sat")
            ? QuestionReach(defs, _rowIdentities) : null;
        var reachesPartition = _partitions.Count > 0 && answers.Values.Any(a => a.Answer == "sat")
            ? QuestionReach(defs, _partitions.Select(p => p.Same.Smt)) : null;
        var reachesGroup = _groupSymbols.Count > 0 && answers.Values.Any(a => a.Answer == "sat")
            ? QuestionReach(defs, _groupSymbols, _groupFacts) : null;
        var reachesOrderScan = _inferredOrderState.Count > 0 && answers.Values.Any(a => a.Answer == "sat")
            ? QuestionReach(HasAggregateSpec || _largestSums.Count != 0 ? QuantifiedDefinitions(defs) : defs, _inferredOrderState) : null;
        Dictionary<int, string> exactFolds = new();
        if (reachesFold != null && _decimalSums.Count + _shortAggregates.Count == _foldNames.Count)
        {
            // An exact presence bit can already refute a check. Try the
            // small input first for it too, keeping the original witness
            // if only a longer array works.
            var candidates = answers.Where(a => a.Value.Answer == "sat"
                && (_maskedLengths.Count != 0 || reachesFold(_obligations[a.Key])))
                .Select(a => a.Key).ToList();
            if (candidates.Count != 0)
            {
                string quantified = QuantifiedDefinitions(defs);
                string exact = ShortFoldInputs();
                foreach (string bounds in AggregateWitnessBounds())
                {
                    string witness = exact + bounds;
                    var trial = Ask(quantified + witness, candidates, "(check-sat)", Math.Min(seconds, 2), inputs, out var error);
                    if (error != null) return error;
                    foreach (var (i, answer) in trial)
                        if (answer.Answer == "sat")
                        {
                            answers[i] = answer;
                            exactFolds[i] = witness;
                        }
                    candidates.RemoveAll(i => exactFolds.ContainsKey(i) || !reachesFold(_obligations[i]));
                    if (candidates.Count == 0) break;
                }
            }
        }
        HashSet<int>? ambiguousPriority = null;
        if (_priorityReads.Count != 0 && answers.Values.Any(a => a.Answer == "sat"))
            ambiguousPriority = ConfirmPriorityFailures(QuantifiedDefinitions(defs), answers, seconds, inputs);
        var reachesTextSummary = _textSummaries.Count > 0 && answers.Values.Any(a => a.Answer == "sat")
            ? QuestionReach(QuantifiedDefinitions(defs), _textSummaries.Select(s => s.Result)) : null;
        bool inconclusiveComparison = false;
        // A grid spec is straight-line and admits one traversal. Only
        // obligations after that traversal can rely on its exit summary.
        // If any premise is open, a model of the exit is not a witness.
        int unprovedGridExit = int.MaxValue;
        if (_grid?.Induction is { } grid)
        {
            for (int i = grid.From; i < grid.End; i++)
            {
                if (answers.TryGetValue(i, out var premise) && premise.Answer == "unsat") continue;
                unprovedGridExit = grid.End;
                uncertain ??= _obligations[i].What + " at " + _obligations[i].Where;
                break;
            }
        }
        bool showedCallPair = false;
        HashSet<(string What, string Where)>? schedulesShown = _concurrent == null ? null : [];
        // One confirmed history settles the existential goal across all return
        // paths. Defer unknown goal answers, but always process safety answers.
        var ordered = _machine is { Reach: true }
            ? answers.OrderBy(a => a.Value.Answer == "unknown" && _obligations[a.Key].What == ReachGoal).ThenBy(a => a.Key)
            : answers.OrderBy(a => a.Key);
        foreach (var (index, (answer, originalModel)) in ordered)
        {
            string model = originalModel;
            var o = _obligations[index];
            if (_compareMutation && Found.Any(f => f.MutationDifference && f.Answer == "sat" && !f.UnderInvariant)) break;
            if (answer == "unsat" || confirmedGoal != null && o.What == ReachGoal)
                continue;
            if (o.What == DecimalFoldLimit || o.What == NestedFoldLimit || o.What == ErasedFieldStore)
            {
                uncertain ??= o.What;
                continue;
            }
            List<string>? sampledTexts = null;
            string textFacts = "";
            bool underInvariant = false;
            List<string>? witness = null;
            ConcurrentSchedule? schedule = null;
            if (answer == "sat")
            {
                if (index >= unprovedGridExit) continue;
                if (ambiguousPriority?.Contains(index) == true)
                {
                    uncertain ??= "priority queue tie order is unspecified at " + o.Where;
                    continue;
                }
                bool usesOrderScan = reachesOrderScan?.Invoke(o) == true;
                // A later explicit Decreases can depend on the scan's exit.
                // Retry it from entry like any other dependent assertion.
                bool scanMeasure = _inferredOrderMeasures.Contains((o.AtMethod, o.AtPc));
                if (scanMeasure && o.What == "loop measure does not decrease")
                    SearchShortInputs();
                // A guessed invariant can be too strong on entry or too weak
                // for induction. Its failure alone is not a program failure.
                if (o.What.StartsWith("inferred loop invariant", StringComparison.Ordinal) ||
                    scanMeasure && o.What is "negative loop measure" or "loop measure does not decrease" ||
                    o.What.StartsWith("node induction: ", StringComparison.Ordinal) ||
                    o.What.StartsWith("interval induction: ", StringComparison.Ordinal) ||
                    o.What.StartsWith("grid induction: ", StringComparison.Ordinal))
                {
                    uncertain ??= o.What + " at " + o.Where;
                    continue;
                }
                // A bound or invariant can admit states no concrete array
                // produces. Never present one as a counterexample.
                if (reachesRowIdentity?.Invoke(o) == true)
                {
                    uncertain ??= "contracted row identity inconclusive: " + o.What + " at " + o.Where;
                    continue;
                }
                if (reachesPartition?.Invoke(o) == true)
                {
                    uncertain ??= "grouped reference counts inconclusive: " + o.What + " at " + o.Where;
                    continue;
                }
                if (reachesGroup?.Invoke(o) == true)
                {
                    SearchShortInputs();
                    uncertain ??= "List.groupBy summary inconclusive: " + o.What + " at " + o.Where;
                    continue;
                }
                if (usesOrderScan || reachesIndexScan?.Invoke(o) == true)
                {
                    (_inferredFailureSites ??= []).Add((o.AtMethod, o.AtPc, o.What));
                    string reason = !usesOrderScan ? "inferred dictionary state inconclusive" :
                        _queueLoopName != null ? _queueLoopName + " loop inconclusive" :
                        _mapContractSites != null ? "array map contract inconclusive" : "inferred array order inconclusive";
                    uncertain ??= reason + ": " + o.What + " at " + o.Where;
                    continue;
                }
                if (reachesText?.Invoke(o) == true)
                {
                    uncertain ??= "unknown error message text: " + o.What + " at " + o.Where;
                    continue;
                }
                bool fold = !exactFolds.ContainsKey(index) && reachesFold?.Invoke(o) == true;
                if (fold || reachesSum?.Invoke(o) == true)
                {
                    uncertain ??= (fold ? "fold invariant" : "integer sum bounds") + " inconclusive: " + o.What + " at " + o.Where;
                    continue;
                }
                // Two independent summaries may choose different results
                // even for a deterministic implementation. A weak invariant
                // can similarly admit unreachable states in either call.
                if (OutcomePolicy.UncertainComparison(IsComparison(index), Relies.Count, _loopValues.Count, _loopMemory.Count))
                {
                    inconclusiveComparison = true;
                    continue;
                }
                // A partial contract can admit a result no execution
                // returns. Retry without taking a summarized text call.
                // Only a witness transfers from this restricted query.
                if (reachesTextSummary?.Invoke(o) == true)
                {
                    var avoid = string.Concat(_textSummaries.Select(s => $"(assert (not {s.Path.Smt}))\n"));
                    var retry = Ask(QuantifiedDefinitions(defs) + avoid, [index], "(check-sat)",
                        Math.Min(seconds, 3), inputs, out var error);
                    if (error != null) return error;
                    if (retry[index].Answer != "sat")
                    {
                        uncertain ??= "deterministic string contract inconclusive: " + o.What + " at " + o.Where;
                        continue;
                    }
                    model = retry[index].Model;
                }
                if (_frameworkText.Count > 0 || _utf8Results.Count > 0 || HasDecoding || _splits.Count > 0)
                {
                    var confirmed = ConfirmTextResult(index, defs, seconds, inputs, model, out sampledTexts, out textFacts);
                    if (confirmed == null)
                    {
                        uncertain ??= "framework text result inconclusive: " + o.What + " at " + o.Where;
                        continue;
                    }
                    model = confirmed;
                }
                if (ComparesCalls(index))
                {
                    // The two orders of a pair of return paths often yield
                    // the same witness with the calls reversed.
                    if (showedCallPair) continue;
                    showedCallPair = true;
                }
                // Keep a single witness per failure, even if many schedules reach it.
                if (schedulesShown != null && !schedulesShown.Add((o.What, o.Where))) continue;
                if (o.What == ReachGoal && _machine is { Reach: true } machine)
                {
                    // A successful goal is never a safety finding. Finish the
                    // batch before publishing a witness, regardless of order.
                    if (sat) continue;
                    if (OpaqueAssumptions.Count == 0 ||
                        TryOpaqueWitness(index, inputs, ref model, ref witnessRetries))
                        confirmedGoal = MachineWitness(machine, model, index);
                    else
                        unconfirmedGoal = true;
                    continue;
                }
                sat = true;
                _listExample = null;
                // Named text examples also require sampleInput terms in the model.
                if (sampledTexts is not { Count: > 0 } && _listInputs.Count != 0 && _concurrent == null && _machine == null && !_deterministic)
                    _listExample = ListExampleFor(index, inputs, exactFolds.GetValueOrDefault(index) + textFacts, unitMapExample, seconds, ref model);
                witness = _concurrent != null ? [ScheduleWitness(model, index, out schedule)]
                    : Describe(model, index, out underInvariant, sampledTexts);
                string shown = string.Join(", ", witness);
                problems.Add($"{o.What}{ComparedValues(index, model)} at {o.Where}" + (shown.Length > 0 ? $" when {shown}" : ""));
                if (EvidenceRules.Explain(CanExplain(index) || Explain && _listExample != null, underInvariant, Found.Any(x => x.Text == problems[^1])))
                    ExplainFailure(o, model, shown);
            }
            else
            {
                string subject = o.What.StartsWith("breaks ", StringComparison.Ordinal) ? o.What["breaks ".Length..]
                    : o.What == "returns false" ? "the return value" : $"the check for ‘{o.What}’";
                string hint = seconds == 0 ? "" : $" Try increasing --timeout (currently {seconds} s per query).";
                problems.Add($"could not decide {subject} at {o.Where}. Z3 returned {answer}." + hint);
            }
            var requirement = answer == "sat" ? o.Requirement : null;
            if (!Found.Any(x => EvidenceRules.Duplicate(x.Text == problems[^1], options.Msbuild,
                x.Caller == o.Caller, x.Requirement == requirement)))
            {
                Found.Add(new(problems[^1], o.AtMethod, o.AtPc, o.Caller, requirement, answer, witness, underInvariant, schedule, o.What,
                    IsComparison(index) && _comparisons![index] is Comparison.Mutation or Comparison.MutationThrow));
                if (options.Replay && answer == "sat")
                    AddReplay(options, o, model, underInvariant, sampledTexts);
            }
        }
        Refuted = sat;
        if (unconfirmedGoal && confirmedGoal == null && problems.Count == 0)
        {
            _inconclusiveWitness = true;
            return UnconfirmedGoal;
        }
        var incomplete = OutcomePolicy.Inconclusive(problems.Count, uncertain != null, inconclusiveComparison);
        if (incomplete == OutcomePolicy.Resolution.SkipInvariant) throw new Unsupported(uncertain!);
        if (incomplete == OutcomePolicy.Resolution.SkipComparison)
            return "skipped: contracts or loop invariants allow different results for the same arguments";
        if (confirmedGoal != null && problems.Count == 0)
        {
            ReachWitness = confirmedGoal;
            return ReachGoal;
        }
        return problems.Count == 0 ? "proved" : string.Join("\n       ", Findings.Shorten(problems.Distinct(), Found));
    }

    // Whether an obligation's question (its path, its property, and every
    // assertion made for all questions) depends on any of the given names.
    static Func<Obligation, bool> QuestionReach(string definitions, IEnumerable<string> names, ISet<string>? localFacts = null)
    {
        var uses = ExpressionReach(definitions, names, includeAssertions: true, localFacts);
        return o => uses(o.Path.Smt) || uses(o.Prop.Smt);
    }

    // A global assertion can affect satisfiability without making an
    // unrelated expression depend on a particular returned value.
    static Func<string, bool> ExpressionReach(string definitions, IEnumerable<string> names,
        bool includeAssertions, ISet<string>? localFacts = null)
    {
        // Each definition uses only names defined before it: one pass in
        // order gives every name's answer (no recursion: chains of memory
        // versions run thousands long).
        var reaches = names.ToHashSet();
        bool global = false;
        bool Uses(string text)
        {
            foreach (System.Text.RegularExpressions.Match mt in SmtToken.Matches(text))
                if (reaches.Contains(mt.Value))
                    return true;
            return false;
        }
        foreach (string line in definitions.Split('\n'))
            if (line.StartsWith("(define-fun ", StringComparison.Ordinal) && SmtToken.Match(line, 12) is { Success: true } name)
            {
                if (Uses(line[(12 + name.Length)..]))
                    reaches.Add(name.Value);
            }
            else if (includeAssertions && line.StartsWith("(assert ", StringComparison.Ordinal) && !global && localFacts?.Contains(line) != true)
                global = Uses(line);
        return text => global || Uses(text);
    }

    // Track the quantifier Booleans each expression reaches through the
    // definitions. A global assertion can affect every counterexample.
    Func<string, HashSet<string>> QuantifierDependencies(string defs, out bool global)
    {
        var reaches = _s.Quantifiers.ToDictionary(x => x.Name, x => new HashSet<string> { x.Name });
        global = false;
        HashSet<string> Uses(string text)
        {
            var names = new HashSet<string>();
            foreach (System.Text.RegularExpressions.Match mt in SmtToken.Matches(text))
                if (reaches.TryGetValue(mt.Value, out var dependencies))
                    names.UnionWith(dependencies);
            return names;
        }
        // Each definition uses only names defined before it. Avoid recursion
        // here as chains of memory versions can run thousands long.
        foreach (string line in defs.Split('\n'))
            if (line.StartsWith("(define-fun ", StringComparison.Ordinal) && SmtToken.Match(line, 12) is { Success: true } name)
            {
                var names = Uses(line[(12 + name.Length)..]);
                if (names.Count > 0) reaches[name.Value] = names;
            }
            else if (line.StartsWith("(assert ", StringComparison.Ordinal) && !global)
                global = Uses(line).Count > 0;
        return Uses;
    }

    const int MaxPairedQuantifiers = 10;
    enum Instances { Goals, Accesses, Focused, All }

    // Z3's own work count for one question to its default solver, a few
    // seconds on a fast machine. Past that, the usual tactic takes over.
    const int QuickWork = 25_000_000;
    // Bounding a 64-bit remainder takes about 750,000 steps.
    const int ExactWork = 2_000_000;
    const string ExactArithmetic = "(check-sat-using smt)";
    // Z3 keeps the limit after (reset), where it would stop later questions.
    const string NoWorkLimit = "(set-option :rlimit 0)\n";

    // Asks z3 each of the given obligations on these definitions: its
    // answer and, for sat, the model's values of the inputs. failure is set
    // when z3 didn't answer them all.
    Dictionary<int, (string Answer, string Model)> Ask(string defs, IEnumerable<int> which, string checkSat, int seconds, string inputs, out string? failure,
        Func<string, HashSet<string>>? dependencies = null, Instances instances = Instances.Goals, int work = 0,
        List<PairPredicate>? pairs = null)
    {
        failure = null;
        var sb = new StringBuilder();
        sb.Append($"(set-option :produce-models true)\n(set-option :timeout {SolverTimeout.Milliseconds(seconds)})\n");
        if (work > 0) sb.Append($"(set-option :rlimit {work})\n");
        sb.Append(defs);
        var asked = which.ToList();
        HashSet<int>? models = null;
        foreach (int i in asked)
        {
            var o = _obligations[i];
            sb.Append("(push)\n");
            string tactic = checkSat;
            if (dependencies != null)
            {
                var path = dependencies(o.Path.Smt);
                var goals = dependencies(o.Prop.Smt);
                goals.ExceptWith(path);
                if (_nestedDecimalScan != null)
                {
                    // Decimal rounding expands at every index. Keep only the
                    // instance at the current guard or the goal's witness.
                    if (o.StopsScan is string q) sb.Append(ScanInstances(q, path));
                    tactic = "(check-sat-using (then simplify propagate-values solve-eqs smt))";
                }
                if (pairs != null)
                {
                    path.UnionWith(goals);
                    PairInstances(sb, path, pairs);
                }
                else if (_priorityUpdates.Contains(o.Prop.Smt))
                {
                    // The total must balance regardless of the relative order
                    // of the entries. It needs no quantified comparisons.
                    tactic = "(check-sat-using qfaufbv)";
                }
                else if (_s.BoundWideProducts && _priorityPredicates.Contains(o.Prop.Smt))
                {
                    // Keep unrelated score and array-bound predicates out of
                    // this local trial. Only an unsat answer discharges it.
                    path.IntersectWith(_priorityPredicates);
                    sb.Append(_s.QuantifierHints(path: path, goals: goals, accesses: _priorityPositions));
                    tactic = "(check-sat-using qfaufbv)";
                }
                else if (goals.Count > 0 || instances != Instances.Goals || (_s.HasRangeAccesses || HasTextIndices) && path.Count > 0)
                {
                    // An extremum is attained either at the previous
                    // witness or at the window just read. Instantiate the
                    // existential goal at both kinds of index.
                    if (instances == Instances.Goals && goals.Count == 1 && _windowWitnesses.Overlaps(path) &&
                        _s.Quantifiers.Any(q => q.Exists && goals.Contains(q.Name)))
                    {
                        path.IntersectWith(_windowWitnesses);
                        (path, goals) = (goals, path);
                    }
                    // A short-circuit return can put the last predicate on
                    // the path instead of in the goal. Try its witness first.
                    else if (instances == Instances.Focused && goals.Count == 0)
                        goals.Add(_s.Quantifiers.Last(q => path.Contains(q.Name)).Name);
                    // In (forall P) == (forall Q), either side may be false.
                    // Instantiate each at the other's witness, including any
                    // such comparison in the path. Bound the quadratic cost.
                    else if (_s.BoundWideProducts && goals.Count == 0 && o.Prop.K != false)
                    {
                        // Bound a score using the input ranges. Instantiating
                        // queue order at every score witness is unnecessary.
                        path.ExceptWith(_priorityPredicates);
                    }
                    else if (instances is Instances.All or Instances.Focused && path.Count + goals.Count <= MaxPairedQuantifiers)
                    {
                        // Membership often needs no adjacent-element facts.
                        if (instances == Instances.Focused)
                            foreach (var q in _s.Quantifiers)
                                if (path.Contains(q.Name) && _s.WitnessIndices.Any(i => i.Q == q.Q))
                                    path.Remove(q.Name);
                        path.UnionWith(goals);
                        goals = path;
                    }
                    IEnumerable<string>? reads = null;
                    if (_rowReads.Count != 0 && _s.BoundWideProducts && goals.Count == 0 && o.Prop.K != false)
                    {
                        // Original row indices instantiate input bounds.
                        // Only sorted positions instantiate the scan history.
                        var history = path.Where(_scoreHistory.Contains).ToHashSet();
                        path.ExceptWith(history);
                        reads = i < _firstChoice ? _rowReads : _choiceReads;
                        if (i >= _firstChoice && history.Count != 0)
                            sb.Append(_s.QuantifierHints(path: history, goals: [], accesses: _choiceRanks));
                    }
                    sb.Append(_s.QuantifierHints(path: path, goals: goals, predicateIndex: o.PredicateIndex, accesses: reads,
                        byRange: _s.HasRangeAccesses && instances == Instances.Goals));
                    // Keep the two scans' symbolic reads as functions.
                    // Bit-blasting all pairs of indices is expensive here.
                    if (_columns.Count != 0)
                        tactic = "(check-sat-using (then (using-params simplify :mul2concat true :bv-sort-ac true) propagate-values solve-eqs smt))";
                    else if (_wordWitness > 0 || _s.BoundWideProducts) tactic = "(check-sat-using (then simplify propagate-values solve-eqs smt))";
                    else if (_nestedDecimalScan == null) tactic = InstanceCheck;
                }
            }
            // A check inside one predicate can need what the others say
            // about the item at its own index.
            else if (_s.ItemFunctions && !_s.Nested && o.PredicateIndex is string own)
                foreach (var x in _s.Quantifiers)
                    sb.Append(x.Exists ? $"(assert (=> (not {x.Name}) (not (each_{x.Q} {own}))))\n" : $"(assert (=> {x.Name} (each_{x.Q} {own})))\n");
            // Comparing two queue schedules gives both sets of reads to
            // every obligation. Keep them as functions instead of expanding
            // the equality constraints for every pair of symbolic indices.
            if (tactic == InstanceCheck && _orderedSchedules > 1)
                tactic = ProductQuery.Check;
            else if (tactic == InstanceCheck && (_shiftedReads.Count != 0 || _sortedSnapshots.Count != 0 || _s.HasRangeAccesses || _frequencies.Count > 0 || _tailIndices != 0 ||
                _s.Quantifiers.Count >= MaxPairedQuantifiers && _loopValues.Count > 0))
                tactic = Smt.CheckScaledIndices;
            sb.Append($"(assert (and {o.Path.Smt} (not {o.Prop.Smt})))\n(echo \"#{i}\")\n{tactic}\n");
            string values = dependencies == null ? ModelTerms(inputs, i) : "";
            if (values.Length > 0)
            {
                (models ??= []).Add(i);
                sb.Append($"(get-value ({values}))\n");
            }
            sb.Append("(pop)\n");
        }
        if (work > 0) sb.Append(NoWorkLimit);
        return Solve(sb.ToString(), asked, "unsat", out failure, models);
    }

    Dictionary<int, (string Answer, string Model)> Solve(string script, List<int> asked, string? cacheAnswer, out string? failure, HashSet<int>? models = null)
    {
        failure = null;
        // A cached answer costs no work, so a search that depends on a helper
        // could go further on a second run. Ask again and give the same result.
        if (_solver.CountWork && OpaqueAssumptions.Count != 0) cacheAnswer = null;
        string? memoryKey = QueryPlan.Match(cacheAnswer ?? "", SolverAnswer.Unsat) ? _solver.CacheKey(script) : null;
        if (QueryPlan.TryMemory(cacheAnswer ?? "", world.Cache != null) && _solver.Proved(memoryKey))
            return asked.ToDictionary(i => i, _ => ("unsat", ""));
        string? key = null;
        if (cacheAnswer != null && world.Cache?.TryReuse(script, nativeWidth, cacheAnswer, out key) == true)
            return asked.ToDictionary(i => i, _ => (cacheAnswer, ""));

        var (output, errors, clean) = _solver.Run(script);
        var expected = SolverRules.ParseAnswer(cacheAnswer ?? "");
        var answers = Solver.ReadBatch(output, asked, expected, models, out int matching, out var error);
        var result = QueryPlan.Complete(asked.Count, answers.Count, matching, clean, error != null);
        if (result == BatchResult.Reject)
            failure = $"z3 failed: {answers.Count} of {asked.Count} answered\n{error}\n{errors}".TrimEnd();
        else if (result == BatchResult.Cache)
        {
            if (key != null) world.Cache?.Record(key);
            else _solver.Remember(memoryKey);
        }
        return answers;
    }

    // A field's object in a counterexample, by name (an input, or one met
    // in a field: Link#1); those named are shown after the inputs.
    readonly HashSet<int> _mentioned = new();
    // Number string identities in display order, even when the text is identical.
    readonly Dictionary<BigInteger, int> _stringNumbers = new();
    int StringNumber(BigInteger id) => _stringNumbers.TryGetValue(id, out int n)
        ? n : _stringNumbers[id] = _stringNumbers.Count + 1;
    // A string input's or literal's id in the model: a field holding it
    // shows the input's name, or the literal's text.
    readonly Dictionary<BigInteger, string> _stringInputIds = new();
    // An object that can't be of the field's type is one the model left
    // A name as an SMT symbol: letters, digits and _ as they are, any other
    // character (F#'s to', ``two words``, non-ASCII) as $hex$.
    static string SmtName(string name)
    {
        var sb = new StringBuilder();
        foreach (char c in name)
            sb.Append(c is (>= 'a' and <= 'z') or (>= 'A' and <= 'Z') or (>= '0' and <= '9') or '_' ? c.ToString() : $"${(int)c:x}$");
        return sb.ToString();
    }

    // An input's name (in_<SmtName> or sq_<SmtName>) as written in the source.
    static string InputName(string inName)
        => System.Text.RegularExpressions.Regex.Replace(inName[3..], @"\$([0-9a-f]+)\$", g => ((char)Convert.ToInt32(g.Groups[1].Value, 16)).ToString());

    // free (a field never read), not that one.
    string ObjectName(BigInteger id, string type, string unknown = "an object not modelled")
    {
        if (id.IsZero)
            return "null";
        if (_opaqueTypes.Contains(type))
            return unknown;
        for (int k = 0; k < _regions.Count; k++)
            if (_regions[k].IsObject && IdOf(k).K == (ulong)id && (type is null || IsA(_regions[k].RequireLayout().Type, type) != false))
            {
                _mentioned.Add(k);
                return _regions[k].Name.StartsWith("in_", StringComparison.Ordinal) ? InputName(_regions[k].Name) : _regions[k].Name;
            }
        return unknown;
    }

    // A region's bytes in a model, as one number (little-endian).
    static BigInteger MemValue(string model, string fn, int size)
    {
        BigInteger v = 0;
        for (int k = size - 1; k >= 0; k--)
        {
            var b = System.Text.RegularExpressions.Regex.Match(model, $@"\(\({fn} (?:\(_ bv{k} 64\)|#x{k:x16})\) #x([0-9a-f]+)\)"); // z3 writes the index either way
            v = (v << 8) | (b.Success ? Convert.ToByte(b.Groups[1].Value, 16) : 0);
        }
        return v;
    }

    List<string> Describe(string model, int obligation, out bool underInvariant, List<string>? sampledTexts)
    {
        underInvariant = false;
        if (_machine != null) return [MachineWitness(_machine, model, obligation)];
        _mentioned.Clear();
        _stringNumbers.Clear();
        string? Value(string expr)
        {
            var g = System.Text.RegularExpressions.Regex.Match(model, @"\(" + System.Text.RegularExpressions.Regex.Escape(expr).Replace(@"\ ", @"\s+") + @"\s+(#x[0-9a-f]+|#b[01]+)\)");
            return g.Success ? g.Groups[1].Value : null;
        }
        // ((v #x80000000) (w #x0000000000000001))
        var parts = new List<string>();
        if (_obligations[obligation].SetupArguments is { Length: > 0 } args)
        {
            var tuple = args.Select(a => Value(a.Name) is string bits && Literal(bits) is BigInteger value
                ? Shown(value, a.Slot) : null).ToArray();
            if (tuple.All(v => v != null)) parts.Add("overlapping arguments = (" + string.Join(", ", tuple) + ")");
        }
        if (_writerSample is { } writerSample)
            parts.Add($"{InputName(writerSample.Name)} = " + (writerSample.Ctor == null ? "TextWriter.Null" : $"new {TypeShort(DeclaringType(writerSample.Ctor))}()"));
        bool inputs = _inputs.Count + _spanInputs.Count + _sharedShown.Count + _objectInputs.Count + _choiceInputs.Count + _nullInputs.Count + _stringInputs.Count > 0;
        var nulls = _nullInputs.Where(n => model.Contains($"({n}_null true)", StringComparison.Ordinal)).ToHashSet();
        var hidden = HiddenChoiceParts(Value, nulls, parts);
        foreach (string n in nulls)
            if (!hidden.Contains(n)) parts.Add($"{InputName(n)} = null");
        _stringInputIds.Clear();
        var exactTexts = new Dictionary<BigInteger, string>();
        // A record field normally displays only an identity. The retry
        // supplies its exact text when the corresponding sample was used.
        if (sampledTexts != null)
            for (int i = 0; i < sampledTexts.Count; i++)
                if (Value($"sampleInput{i}") is string sample && Literal(sample) is BigInteger id && !id.IsZero)
                    exactTexts[id] = _stringInputIds[id] = Quoted(sampledTexts[i], sampledTexts[i].Length, sampledTexts[i].Length);
        foreach (string name in _stringInputs)
            if (!hidden.Contains(name) && Value(name) is string bits && Literal(bits) is BigInteger iv && !iv.IsZero)
                _stringInputIds.TryAdd(iv, InputName(name));
        foreach (var (text, lit) in _literalIds)
            if (System.Text.RegularExpressions.Regex.Match(model, @"\(" + lit.Smt + @"\s+(#x[0-9a-f]+|#b[01]+)\)") is { Success: true } lm
                && Literal(lm.Groups[1].Value) is BigInteger lv)
                _stringInputIds.TryAdd(lv, Quoted(text, text.Length));
        ReadMapExamples(Value);
        var displayed = _deterministic && !ComparesCalls(obligation) ? _inputs.Take(_secondInputStart) : _inputs;
        if (_listExample != null)
            foreach (string name in _singleRows)
                parts.Add($"{InputName(name)} = {ListText(_listExample.Inputs[name])}");
        foreach (var (name, slot, bits) in displayed)
        {
            if (hidden.Contains(name)) continue;
            if (_readPaths.TryGetValue(name, out var path) && model.Contains($"({path.Smt} false)")) continue;
            if (_listExample != null && name.EndsWith("$2e$Length", StringComparison.Ordinal)
                && _listExample.Inputs.TryGetValue(name[..^10], out var list))
            {
                parts.Add($"{InputName(name[..^10])} = {ListText(list)}");
                continue;
            }
            int at = model.IndexOf("(" + name + " ", StringComparison.Ordinal);
            if (at < 0) continue;
            int start = at + name.Length + 2, end = model.IndexOf(')', start);
            string lit = model[start..end].Trim();
            if (slot.Number == NumberKind.Decimal)
            {
                bool negative = lit.StartsWith("(- ", StringComparison.Ordinal);
                if (BigInteger.TryParse(negative ? lit[3..] : lit, out BigInteger units))
                {
                    parts.Add($"{InputName(name)} = {ShowDecimal(negative ? -units : units)}");
                    continue;
                }
            }
            // z3 writes #x.. or #b..; (_ bvN W) is valid SMT-LIB too. Anything
            // else is shown as z3 wrote it rather than guessed.
            if (Literal(lit) is not BigInteger k) { parts.Add($"{InputName(name)} = {lit}"); continue; }
            if (name.StartsWith("sq_", StringComparison.Ordinal) && name.EndsWith("_len", StringComparison.Ordinal))
            {
                string array = name[..^4];
                if (!nulls.Contains(array))
                    parts.Add(_ordinalTrial && _nullEntries.Keys.Any(input => input.Length?.Smt == name)
                        ? $"{InputName(array)} = {System.Text.Json.JsonSerializer.Serialize(OrdinalSample)}"
                        : $"{InputName(array)}.Length = {k}");
                continue;
            }
            if (_tableInputs.TryGetValue(name, out var table))
            {
                if (!nulls.Contains(table.Name))
                    parts.Add(_mapExamples.TryGetValue((table.Version, BigInteger.Zero), out var example)
                        ? $"{InputName(table.Name)} = {example}" : $"{InputName(table.Name)}.Count = {k}");
                continue;
            }
            string shown = slot.Type is null && slot.Number == NumberKind.Bits ? $"{(slot.Signed ? ConstantBits.SignExtend((ulong)k, bits) : (ulong)k)} (0x{(ulong)k:X})" : Shown(k, slot with { Bits = bits });
            string label = _inputLabels.GetValueOrDefault(name) ?? InputName(name);
            if (_deterministic) label = StaticInputLabel(label);
            if (_inputOffsets.TryGetValue(name, out var offset))
            {
                string Minutes(Val val) => Value(val.Smt) is string raw && Literal(raw) is BigInteger ticks
                    ? (unchecked((long)(ulong)ticks) / (long)PerMinute).ToString() : "?";
                string offsets = ComparesCalls(obligation) && _secondOffsets.TryGetValue(name, out var other)
                    ? $"first offset {Minutes(offset)} min, second offset {Minutes(other)} min"
                    : $"offset {Minutes(offset)} min";
                shown = $"{shown} UTC ticks ({offsets})";
            }
            parts.Add($"{label} = {shown}");
        }
        if (_listExample?.Difference is { } difference) parts.Add(difference);
        // A model after induction can describe an unreachable loop head
        // allowed by a weak invariant. Distinguish it from concrete inputs.
        foreach (var (from, path, name, slot, label) in _loopValues)
        {
            if (obligation < from || model.Contains($"({path.Smt} false)")) continue;
            underInvariant = true;
            var match = System.Text.RegularExpressions.Regex.Match(model, $@"\({name} (#x[0-9a-f]+|#b[01]+)\)");
            if (match.Success && Literal(match.Groups[1].Value) is BigInteger k)
                parts.Add($"{label} = {Shown(k, slot)} (under invariant)");
        }
        foreach (var (from, path, cut) in _loopMemory)
            if (obligation >= from && !model.Contains($"({path.Smt} false)"))
            {
                underInvariant = true;
                parts.Add($"loop IL_{cut:x4} memory (under invariant)");
            }
        var sharedLists = new List<(string Name, BigInteger Count)>();
        foreach (var (name, layout) in _objectInputs)
        {
            if (nulls.Contains(name))
                continue;
            if (DescribeWriter(name, Value) is string writer)
            {
                parts.Add($"{InputName(name)} = {writer}");
                continue;
            }
            if (SharedListOf(layout.Type) != null)
            {
                sharedLists.Add((name, MemValue(model, name + "_mem", layout.Size)));
                continue;
            }
            BigInteger v = 0;
            for (int k = layout.Size - 1; k >= 0; k--)
            {
                var b = System.Text.RegularExpressions.Regex.Match(model, $@"\(\({name}_mem (?:\(_ bv{k} 64\)|#x{k:x16})\) #x([0-9a-f]+)\)"); // z3 writes the index either way
                v = (v << 8) | (b.Success ? Convert.ToByte(b.Groups[1].Value, 16) : 0);
            }
            parts.Add($"{InputName(name)} = {Shown(v, new Slot(0, ByteRanges.Bits(layout.Size), false) { Type = layout.Type })}");
        }
        // An input of several types: the one it is, and its fields.
        foreach (var (name, id) in _choiceInputs)
        {
            if (hidden.Contains(name)) continue;
            var lit = System.Text.RegularExpressions.Regex.Match(model, $@"\({System.Text.RegularExpressions.Regex.Escape(id)} (#x[0-9a-f]+|#b[01]+)\)");
            if (!lit.Success || Literal(lit.Groups[1].Value) is not BigInteger k)
                continue;
            int region = Enumerable.Range(0, _regions.Count).FirstOrDefault(r => _regions[r].IsObject && IdOf(r).K == (ulong)k, -1);
            if (region < 0)
            {
                parts.Add($"{InputName(name)} = null");
                continue;
            }
            Layout l = _regions[region].RequireLayout();
            // A choice payload can name a direct argument or a shared pooled
            // record. Display its identity and describe the fields once.
            if (name.StartsWith("fs_", StringComparison.Ordinal))
            {
                parts.Add($"{InputName(name)} = {ObjectName(k, l.Type)}");
                continue;
            }
            // One a static constructor made (an F# case without fields): its name.
            if (!_poolMem.ContainsKey(region))
            {
                parts.Add($"{InputName(name)} = {_regions[region].Name}");
                continue;
            }
            parts.Add($"{InputName(name)} = {TypeShort(l.Type)} {Shown(MemValue(model, $"obj{region}_mem", l.Size), new Slot(0, ByteRanges.Bits(l.Size), false) { Type = l.Type })}");
        }
        parts.AddRange(DescribeListReads(model, nulls));
        // Objects met in fields that the fields above name, as they were.
        var described = new HashSet<int>();
        while (_mentioned.FirstOrDefault(k => !described.Contains(k) && _poolMem.ContainsKey(k), -1) is int obj and >= 0)
        {
            described.Add(obj);
            Layout l = _regions[obj].RequireLayout();
            parts.Add($"{_regions[obj].Name} = {Shown(MemValue(model, $"obj{obj}_mem", l.Size), new Slot(0, ByteRanges.Bits(l.Size), false) { Type = l.Type })}");
        }
        var sharedNames = new Dictionary<(string, BigInteger), int>();
        foreach (var (name, type, address, element) in _sharedShown)
            if (!element) parts.Add($"{InputName(name)} = {SharedText(type, address, Value, sharedNames)}");
        void ShowItems(string name, BigInteger n)
        {
            var items = _sharedShown.Where(x => x.Element && x.Name == name).Take((int)BigInteger.Min(n, 2))
                .Select(x => SharedText(x.Class, x.Address, Value, sharedNames)).ToList();
            if (items.Count < n) items.Add("...");
            parts.Add($"{_arrayNames.GetValueOrDefault(name) ?? InputName(name)} = {n} items [{string.Join(", ", items)}]");
        }
        foreach (var (name, count) in sharedLists) ShowItems(name, count);
        foreach (var span in _spanInputs)
        {
            var (name, elem, spanMem, spanStart, element) = span;
            if (nulls.Contains(name))
                continue;
            var len = System.Text.RegularExpressions.Regex.Match(model, $@"\({name}_len #x([0-9a-f]+)\)");
            if (!len.Success) continue;
            int n = Convert.ToInt32(len.Groups[1].Value, 16);
            if (elem == 16 && n > 0 && spanStart is null)
            {
                // Only decimal has 16-byte elements. Show the value, as
                // the memory layout used in the proof is internal.
                string first = ShowPackedDecimal(MemValue(model, spanMem, 16));
                parts.Add($"{InputName(name)} = {n} items [{first}{(n > 1 ? " ..." : "")}]");
                continue;
            }
            if (SharedOf(element) != null)
            {
                ShowItems(name, n);
                continue;
            }
            var bytes = new List<string>();
            long total = TextMemory.DisplayBytes(n, elem);
            for (int k = 0; k < Math.Min(total, 16); k++)
            {
                var b = spanStart is null
                    ? System.Text.RegularExpressions.Regex.Match(model, $@"\(\({spanMem} (?:\(_ bv{k} 64\)|#x{k:x16})\) #x([0-9a-f]+)\)") // z3 writes the index either way
                    : System.Text.RegularExpressions.Regex.Match(model, System.Text.RegularExpressions.Regex.Escape(SpanByte(span, k)).Replace(@"\ ", @"\s+") + @"\s+#x([0-9a-f]+)\)");
                bytes.Add(b.Success ? b.Groups[1].Value.ToUpperInvariant() : "??");
            }
            if (_runeInputs.Contains(name)) ShowValidRunes(bytes);
            if (element == NullableInt)
            {
                // The presence byte and the little-endian payload form
                // one logical value. Omit partial items at the cutoff.
                var items = new List<string>();
                for (int i = 0; i + elem <= bytes.Count; i += elem)
                {
                    var item = bytes.GetRange(i, elem);
                    item.Reverse();
                    items.Add(item.Contains("??") ? "?" : ShowNullable(Literal("#x" + string.Concat(item))!.Value, element));
                }
                if (items.Count < n) items.Add("...");
                parts.Add($"{_arrayNames.GetValueOrDefault(name) ?? InputName(name)} = {n} items [{string.Join(", ", items)}]");
                continue;
            }
            string from = "";
            if (spanStart is not null && System.Text.RegularExpressions.Regex.Match(model, $@"\({spanStart} #x([0-9a-f]+)\)") is { Success: true } st)
                from = $" from byte {Convert.ToUInt64(st.Groups[1].Value, 16)} of {spanMem[3..^4]}'s memory";
            parts.Add($"{_arrayNames.GetValueOrDefault(name) ?? InputName(name)} = {n} items{from} [{string.Join(" ", bytes)}{(total > 16 ? " ..." : "")}]");
        }
        // Print the full bounded input on a plain-text mutation trial.
        foreach (string name in _stringInputs)
        {
            if (hidden.Contains(name)) continue;
            // z3 writes the index either way.
            string? Byte(int k)
            {
                var g = System.Text.RegularExpressions.Regex.Match(model, $@"\(\(str_byte\s+{System.Text.RegularExpressions.Regex.Escape(name)}\s+(?:\(_ bv{k} 64\)|#x{k:x16})\)\s+(#x[0-9a-f]+|#b[01]+)\)");
                return g.Success ? g.Groups[1].Value : null;
            }
            if (Value(name) is not { } idLit || Literal(idLit) is not BigInteger id)
                continue;
            if (id.IsZero)
            {
                parts.Add($"{InputName(name)} = null");
                continue;
            }
            if (Value($"(str_len {name})") is not { } lenLit || Literal(lenLit) is not BigInteger n)
                continue;
            var text = new StringBuilder();
            for (int k = 0; k < TextMemory.Prefix((int)n, StringPreview); k++)
            {
                BigInteger lo = Byte(2 * k) is { } l && Literal(l) is BigInteger x ? x : 0;
                BigInteger hi = Byte(2 * k + 1) is { } h && Literal(h) is BigInteger y ? y : 0;
                text.Append(TextMemory.Decode((byte)lo, (byte)hi));
            }
            string label = _choiceParameters.Count != 0 && _stringIdentityTests != 0 ? $" #{StringNumber(id)}" : "";
            string shown = exactTexts.TryGetValue(id, out var exact) ? exact : Quoted(text.ToString(), n, StringPreview);
            parts.Add($"{InputName(name)} = {shown} ({n} char{(n == 1 ? "" : "s")}){label}");
        }
        // Nothing shown: a spec without inputs gets no text (Z3's model then
        // names only the prover's own functions); one with inputs of a kind
        // not shown here gets the model as Z3 wrote it.
        if (parts.Count == 0 && inputs && !string.IsNullOrWhiteSpace(model))
            parts.Add(model.Trim());
        return parts;
    }

    int StringPreview => Math.Max(16, _plainTextLimit ?? 0);

    // A string's first 16 chars as C# would write them, `...` past them.
    static string Quoted(string text, BigInteger length, int limit = 16)
    {
        var sb = new StringBuilder("\"");
        foreach (char c in text.Take(limit))
            sb.Append(c is >= ' ' and <= '~' and not '"' and not '\\' ? c.ToString() : $"\\u{(int)c:x4}");
        return sb.Append(length > limit ? "...\"" : "\"").ToString();
    }

    // A span input's k-th byte as SMT: in its own memory, or from its start
    // in memory it shares.
    static string SpanByte(SpanInput sp, int k)
        => sp.Start is null ? $"({sp.Mem} (_ bv{k} 64))" : $"({sp.Mem} (bvadd {sp.Start} (_ bv{k} 64)))";

    // A field as its code names it: C#'s <Total>k__BackingField and F#'s
    // Total@ are Total.
    static string FieldShown(string name)
        => name.StartsWith('<') && name.IndexOf('>') is > 0 and int end ? name[1..end] : name.TrimEnd('@');

    static BigInteger? Literal(string lit)
    {
        if (lit.StartsWith("#x")) return BigInteger.Parse("0" + lit[2..], System.Globalization.NumberStyles.HexNumber);
        if (lit.StartsWith("#b")) return lit[2..].Aggregate(BigInteger.Zero, (v, c) => (v << 1) | (c - '0'));
        if (lit.StartsWith("(_ bv") && BigInteger.TryParse(lit[5..].Split(' ')[0], out BigInteger k)) return k;
        return null;
    }

    // A value as its type has it: a bool, an enum's name, a struct's or
    // object's fields.
    string Shown(BigInteger v, Slot slot)
    {
        if (slot.Kind == 'u') return "()";
        if (slot.Cases is { } cases) return ShowCase(v, slot.Kind, cases);
        if (slot.Type?.StartsWith(NullableType + "<", StringComparison.Ordinal) == true)
            return ShowNullable(v, slot.Type);
        if (slot.Number == NumberKind.Float)
            return ShowFloat((ulong)v, slot.Bits);
        if (slot.Number == NumberKind.Decimal)
            return ShowPackedDecimal(v);
        if (slot.Kind == 'o')
            return ObjectName(v, slot.RequireType());
        if (slot.Kind == 'a')
            return ArrayName(v);
        if (slot.Kind == 'D')
            return v.IsZero ? "null" : _mapExamples.GetValueOrDefault((slot.RequireType(), v), "map (entries not displayed)");
        if (slot.Kind == 'l')
            return v.IsZero ? "null" : $"list of length {v & int.MaxValue}";
        if (slot.Kind == 'z')
            return v.IsZero ? "null" : _stringInputIds.TryGetValue(v, out string? known) ? known
                : $"string #{StringNumber(v)}";
        if (slot.Type == "Boolean")
            return v.IsZero ? "false" : "true";
        if (slot.Type is { } t && world.EnumNames.TryGetValue(t, out var names))
        {
            // Its constants are kept sign-extended to 64 bits.
            BigInteger sv = slot.Signed && slot.Bits > 0 && v >= BigInteger.One << (slot.Bits - 1) ? v - (BigInteger.One << slot.Bits) : v;
            ulong key = sv.Sign < 0 ? unchecked((ulong)(long)sv) : (ulong)sv;
            return names.TryGetValue(key, out string? n) ? $"{n} ({sv})" : sv.ToString();
        }
        if (slot.Type == "System.Guid" && FrameworkGuid())
        {
            var bytes = new byte[16];
            if (!v.TryWriteBytes(bytes, out _, isUnsigned: true)) throw new Unsupported("invalid Guid in model");
            return new Guid(bytes).ToString();
        }
        if (slot.Type is { } lt && _layouts.TryGetValue(lt, out Layout? l) && l is not null)
            return l.Fields.Count == 0 ? "{ }" : "{ " + string.Join(", ", l.Fields.Select(fl =>
                $"{FieldShown(fl.Name)} = {Shown((v >> (8 * fl.Offset)) & ((BigInteger.One << fl.Slot.Bits) - 1), fl.Slot)}")) + " }";
        if (slot.Signed && slot.Bits > 0 && v >= BigInteger.One << (slot.Bits - 1))
            v -= BigInteger.One << slot.Bits;
        return v.ToString();
    }
}
