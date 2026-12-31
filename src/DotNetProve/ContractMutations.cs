using System.Reflection.Metadata;
using System.Reflection.PortableExecutable;
using System.Text.Json;

sealed partial class Proof
{
    sealed record OmittedEnsures(MethodRef Method, int Start, int Pc, int End);
    OmittedEnsures? _omitEnsures;

    // Only original proofs are reusable. An omission changes the information
    // available inside a caller, never the contract it must establish.
    readonly Dictionary<(MethodRef, int), TrialResult> _contractBaselines = new();

    TrialResult ContractBaseline(Options options, Solver solver, MethodRef method, int width)
    {
        var key = (method, width);
        if (_contractBaselines.TryGetValue(key, out var result)) return result;
        _contractBaselines[key] = new("recursive contract dependency");
        return _contractBaselines[key] = MutationTrial(options, solver, method, width);
    }

    List<OmittedEnsures> Guarantees(MethodRef method)
    {
        if (!MutationSignature(method, false, contracts: true) || !Contracts(method).Has) return [];
        // Use the interpreter's validated boundaries, including all OldValue
        // operands that the two normal passes would evaluate separately.
        List<OmittedEnsures> guarantees = [];
        var parts = ContractParts(method, guarantees);
        if (parts.Problem != null) throw new Unsupported(parts.Problem);
        return guarantees;
    }

    // An empty selection is not evidence of a missing compiler symbol.
    // Report visible clauses, including ones on unsupported signatures.
    string MissingGuarantee(MethodRef method, bool assemblyHasClauses)
    {
        var clauses = Clauses(method);
        if (clauses.Any(c => c.Clause == "Ensures"))
        {
            if (!MutationSignature(method, false, contracts: true))
                return "Ensures is present, but contract mutation requires a static, non-generic method on a non-generic type.";
            if (method.M.IsFSharp && clauses.Where(c => c.Clause == "Ensures").All(c => Copied(method, c.Pc)))
                return "only inlined Ensures from other methods. Select the original callee.";
            return "Ensures is present but could not be isolated for mutation.";
        }
        return assemblyHasClauses ? "no Ensures clause on this method."
            : "no Ensures found. If contracts were expected, check that the build defines CONTRACTS_FULL.";
    }

    sealed record UncheckedCaller(string caller, string reason);

    // A signature alone can bind a missing dependency to an unrelated library.
    // Check the IL reference before using either the target or its caller.
    Callee ExternalContractCall(Module source, World.CallReference reference)
    {
        var call = world.Resolve(source, reference);
        var target = call.Def ?? throw new Unsupported($"missing definition in {reference.AssemblyName ?? source.Name}");
        if (reference.Assembly.IsNil || !target.M.R.IsAssembly || target.Key != reference.Key)
            throw new Unsupported("cannot verify the defining assembly of " + reference.Key);
        var expected = source.R.GetAssemblyReference(reference.Assembly).GetAssemblyName();
        var actual = target.M.ShimTarget ?? target.M.R.GetAssemblyDefinition().GetAssemblyName();
        if (!World.SatisfiesReference(expected, actual))
            throw new Unsupported($"assembly mismatch: expected {expected.FullName}, found {actual.FullName}");
        return call;
    }

    // A direct call identifies a target even when the caller cannot participate in a trial.
    HashSet<(MethodRef Caller, MethodRef Target)> ContractSites(MethodRef[] methods,
        Dictionary<TypeDefinitionHandle, MethodRef> machines, Func<MethodRef, bool> include,
        Func<MethodRef, EntityHandle, Callee?>? resolve = null)
    {
        var sites = new HashSet<(MethodRef, MethodRef)>();
        foreach (var (caller, call, _) in CallerSites(methods, machines, resolve))
            if (call.Def is { } target && include(target))
                sites.Add((caller, target));
        return sites;
    }

    Dictionary<string, List<UncheckedCaller>> UncheckedCallers(
        HashSet<(MethodRef Caller, MethodRef Target)> sites, Dictionary<TypeDefinitionHandle, MethodRef> machines,
        HashSet<MethodRef> uncovered)
    {
        var found = new Dictionary<string, List<UncheckedCaller>>();
        var reported = new HashSet<(MethodRef Source, MethodRef Target)>();
        foreach (var (caller, target) in sites)
        {
            if (!uncovered.Contains(target)) continue;
            var source = caller;
            string reason;
            if (TaskKickoff(caller, machines) is { } kickoff)
            {
                source = kickoff;
                reason = "async state machine, no checked task caller";
            }
            else if (caller.M.HasAttribute(caller.H, "ProveAttribute") || Clauses(caller).Any(c => c.Clause is "Requires" or "Ensures"))
                reason = "call outside the checked contract mutation sites";
            else reason = "no [Prove] or method contract";
            if (!reported.Add((source, target))) continue;
            if (!found.TryGetValue(target.Key, out var list)) found[target.Key] = list = [];
            list.Add(new(source.Key, reason));
        }
        return found;
    }

    sealed record CallerEffect(string caller, string status, string message);
    sealed record GuaranteeResult(string method, int width, string site, SourceSpan? source,
        string status, string message, List<CallerEffect> callers, List<string>? opaqueAssumptions = null,
        List<UncheckedCaller>? uncheckedCallers = null, List<string>? trustedContracts = null);

    GuaranteeResult CheckGuarantee(Options options, Solver solver, OmittedEnsures omit, int width,
        List<MethodRef> callers)
    {
        var target = omit.Method;
        int pc = omit.Pc;
        List<CallerEffect> effects = [];
        var assumed = new SortedSet<string>(StringComparer.Ordinal);
        var trusted = new SortedSet<string>(StringComparer.Ordinal);
        GuaranteeResult Result(string status, string message) =>
            new(target.Key, width, $"IL_{pc:x4}", target.M.SpanAt(target.H, pc), status, message, effects,
                assumed.Count == 0 ? null : [.. assumed], trustedContracts: trusted.Count == 0 ? null : [.. trusted]);
        try
        {
            solver.Budget.ThrowIfCancellationRequested();
            var original = ContractBaseline(options, solver, target, width);
            assumed.UnionWith(original.Opaque);
            trusted.UnionWith(original.Trusted);
            if (!original.Proved) return Result("inconclusive", "original failed: " + original.Message);
            if (callers.Count == 0) return Result("uncovered", "no direct checked callers");
            foreach (var caller in callers)
            {
                solver.Budget.ThrowIfCancellationRequested();
                var baseline = ContractBaseline(options, solver, caller, width);
                assumed.UnionWith(baseline.Opaque);
                trusted.UnionWith(baseline.Trusted);
                if (!baseline.Proved)
                {
                    effects.Add(new(caller.Key, "inconclusive", "original failed: " + baseline.Message));
                    continue;
                }
                var weakened = MutationTrial(options, solver, caller, width, omit: omit);
                assumed.UnionWith(weakened.Opaque);
                trusted.UnionWith(weakened.Trusted);
                // A solver model can choose any result allowed by the remaining
                // guarantees. It is not a concrete trace of the unchanged code.
                if (weakened.Trusted.Except(baseline.Trusted).Any())
                    effects.Add(new(caller.Key, "inconclusive", "omitting the clause requires another trusted contract"));
                else if (weakened.Proved)
                    effects.Add(new(caller.Key, "preserved", "still proved without this clause"));
                else if (weakened.Failure is { } problem)
                    effects.Add(new(caller.Key, "required", "under weakened contract: " + problem.Text));
                else
                    effects.Add(new(caller.Key, "inconclusive", weakened.Message));
            }
            if (effects.Any(c => c.status == "inconclusive")) return Result("inconclusive", "some caller proofs unresolved");
            if (effects.Any(c => c.status == "required")) return Result("required", "a caller loses its proof");
            return Result("preserved", "all direct caller proofs still hold");
        }
        catch (OperationCanceledException) when (solver.Budget.IsCancellationRequested)
        {
            return Result("inconclusive", BudgetEnded(options).Message);
        }
    }

    int AnalyzeContractMutations(Options options, Solver solver, MethodRef[] methods,
        Dictionary<MethodRef, List<MethodRef>> callers, List<string> errors, Func<MethodRef, bool> selected,
        Func<MethodRef, EntityHandle, Callee?>? external)
    {
        // Keep the caller scan in the input assembly, including async state machine ownership.
        var machines = new Dictionary<TypeDefinitionHandle, MethodRef>();
        var sites = external == null ? null : ContractSites(methods, machines, t => t.M != world.Specs && selected(t), external);
        var targets = sites == null ? methods.Where(selected) : sites.Select(s => s.Target).Distinct();
        var uncovered = new HashSet<MethodRef>();
        List<GuaranteeResult> rows = [];
        var hasClauses = new Dictionary<Module, bool>();
        bool AssemblyHasClauses(Module module)
        {
            if (hasClauses.TryGetValue(module, out bool known)) return known;
            return hasClauses[module] = module.R.MethodDefinitions.Any(h =>
                Clauses(world.Resolve(module, h).RequireDefinition()).Any(c => c.Clause is "Requires" or "Ensures"));
        }
        foreach (var method in targets)
        {
            try
            {
                var guarantees = Guarantees(method);
                if (guarantees.Count == 0 && options.Only != null)
                    errors.Add(method.Key + ": " + MissingGuarantee(method, AssemblyHasClauses(method.M)));
                foreach (var omit in guarantees)
                    foreach (int width in options.Widths.Distinct())
                    {
                        var row = CheckGuarantee(options, solver, omit, width, callers.GetValueOrDefault(method) ?? []);
                        if (row.status == "uncovered") uncovered.Add(method);
                        rows.Add(row);
                    }
            }
            catch (Unsupported e) { errors.Add(method.Key + ": " + e.Message); }
        }
        if (rows.Count == 0 && errors.Count == 0)
            errors.Add(options.Only is { } name ? $"No method matching {name}." :
                AssemblyHasClauses(world.Specs) ? "No supported Ensures on static, non-generic methods. Select a method with --only for details."
                : "No matching Ensures. If contracts were expected, check that the build defines CONTRACTS_FULL.");
        if (uncovered.Count != 0)
        {
            sites ??= ContractSites(methods, machines, uncovered.Contains);
            var uncheckedSites = UncheckedCallers(sites, machines, uncovered);
            for (int i = 0; i < rows.Count; i++)
                if (rows[i].status == "uncovered")
                    rows[i] = rows[i] with { uncheckedCallers = uncheckedSites.GetValueOrDefault(rows[i].method) ?? [] };
        }
        bool ok = !_partialMutations && errors.Count == 0 && rows.All(r => r.status == "required");
        var counts = rows.GroupBy(r => r.status).ToDictionary(g => g.Key, g => g.Count());
        if (options.Json)
            Console.WriteLine(JsonSerializer.Serialize(new { expectationsMet = ok, partial = _partialMutations, errors, counts, contracts = rows }));
        else
        {
            foreach (string error in errors) Console.WriteLine(error);
            foreach (var row in rows)
            {
                Console.WriteLine($"{row.status}  {row.method} (nint {row.width}) omit Ensures {row.site}");
                if (row.source is { } src) Console.WriteLine($"    {src.file}({src.line},{src.column})");
                Console.WriteLine("    " + row.message);
                foreach (var effect in row.callers)
                    Console.WriteLine($"    {effect.status}  {effect.caller}  {effect.message}");
                foreach (var site in row.uncheckedCallers ?? [])
                    Console.WriteLine($"    unchecked  {site.caller}: {site.reason}");
                if (row.trustedContracts != null)
                    Console.WriteLine("    conditional on [AssumeContract] " + string.Join(", ", row.trustedContracts));
                if (row.opaqueAssumptions != null)
                    Console.WriteLine("    conditional on pure, total, deterministic " + string.Join(", ", row.opaqueAssumptions));
            }
            Console.WriteLine($"{rows.Count} contract mutations: " + string.Join(", ", counts.Select(c => $"{c.Value} {c.Key}")));
        }
        return ok ? 0 : 1;
    }
}
