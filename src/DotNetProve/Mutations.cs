using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using System.Text.Json;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // Edits belong to a single symbolic run. Neither metadata nor the shared
    // IL reader changes. Every invocation of the target sees the same edit.
    sealed record Mutation(MethodRef Method, int Pc, string Change, ILOpCode? Opcode = null,
        int? Constant = null, string? Test = null, string? ComparisonOperator = null, bool Negate = false,
        bool? Branch = null, bool SwapResult = false, Strengthening? Scope = null,
        int? FieldToken = null, MethodRef? LambdaOwner = null, bool SwapQuantifier = false, SlotEdit? Slot = null, Mutation? Pair = null,
        (int Index, int Target)? SwitchEdit = null, bool ZeroReturn = false);
    Mutation? _mutation;
    MethodRef? _inlineMutationTarget;
    bool _compareMutation, _mutationApplied;
    int? _comparisonConstant;
    int? _plainTextLimit;
    bool PlainBoundary => _plainTextLimit != null && _comparisonConstant is > 2 and < 128;
    Action? _compareScanResults;
    bool? _sameStringLoad;

    // Validation often forwards the exact input on its success arm. If
    // every execution of a single substitution loads the same reference,
    // there is no return difference to search for. Check at the load,
    // before the changed value can affect any path. Freeing scan flags
    // only adds paths, so only unsat establishes identity.
    void CheckStringLoad(Frame f, State st, bool argument, int index, SlotEdit replacement)
    {
        if (_sameStringLoad == false) return;
        _sameStringLoad = _mutation is { Pair: null } && replacement is { Type: "String", Argument: true, Index: >= 0 }
            && !argument && f.LocalRegion[index] < 0 && f.ArgRegion[replacement.Index] < 0
            && _indices.Count == 0 && _shortScans.Count > 0
            && StringIdOf(st.Locals[index]) is { } before && StringIdOf(st.Args[replacement.Index]) is { } after
            && !ResultFeasible(_s.And(st.Path, _s.Not(_s.Compare("=", before, after))));
    }

    static string? OperatorSymbol(string name) => name switch
    {
        "op_LessThan" => "<", "op_LessThanOrEqual" => "<=",
        "op_GreaterThan" => ">", "op_GreaterThanOrEqual" => ">=",
        "op_Equality" => "==", "op_Inequality" => "!=", _ => null
    };

    string? ComparisonType(Callee call)
    {
        if (DecimalComparison(call)) return "decimal";
        if (call.MethodArgs is [var time] && FrameworkTime(time) && GenericComparison(call) != null)
            return time["System.".Length..];
        if (call.HasThis || call.Sig.ReturnType != "Boolean" || call.Sig.ParameterTypes is not [var left, var right]
            || left != right || !FrameworkTime(left) || !call.Key.StartsWith(left + "::", StringComparison.Ordinal)
            || OperatorSymbol(MethodName(call.Key)) == null) return null;
        RequireFrameworkMember(call);
        return left["System.".Length..];
    }

    // A cached lambda may also be invoked by a spec or another helper.
    // Apply its edits only while the selected implementation is executing.
    Mutation? BodyEdit(MethodRef method, int pc)
    {
        if (_mutation is not { Scope: null } edit || edit.Method != method ||
            edit.LambdaOwner != null && !_calls.Contains(edit.LambdaOwner.Key)) return null;
        return edit.Pc == pc ? edit : edit.Pair?.Pc == pc ? edit.Pair : null;
    }

    string EditedOperator(Frame frame, int pc, string name)
    {
        if (BodyEdit(frame.Method, pc) is not { ComparisonOperator: { } replacement })
            return name;
        _mutationApplied = true;
        return replacement;
    }

    IEnumerable<Mutation> Edits(MethodRef method, List<Instruction> body)
    {
        List<Mutation> swaps = [];
        var hidden = InterpolationSites(method, body, swaps);
        foreach (var swap in swaps) yield return swap;
        for (int index = 0; index < body.Count; index++)
        {
            var ins = body[index];
            int pc = ins.Pc;
            var code = ins.Code;
            if (ins.SwitchTargets is { } cases)
            {
                // Use one representative per destination for the default,
                // and at most one other destination per case, even for large tables.
                var arms = cases.Index().Where(a => a.Item != ins.End).DistinctBy(a => a.Item).ToArray();
                foreach (var (i, target) in cases.Index())
                {
                    if (target != ins.End)
                        yield return new(method, pc, $"switch case {i} -> default", SwitchEdit: (i, ins.End));
                    foreach (var (other, to) in arms.Where(a => a.Item != target).Take(1))
                        yield return new(method, pc, $"switch case {i} -> case {other}", SwitchEdit: (i, to));
                }
                foreach (var (i, target) in arms)
                    yield return new(method, pc, $"switch default -> case {i}", SwitchEdit: (-1, target));
            }
            ILOpCode? replacement = code switch
            {
                Add => Sub,
                Sub or Mul => Add,
                ILOpCode.And or Xor => ILOpCode.Or,
                ILOpCode.Or => ILOpCode.And,
                _ => null
            };
            if (replacement is { } otherOp)
                yield return new(method, pc, $"{code} -> {otherOp}", Opcode: otherOp);
            if (IntLiteral(ins) is int n && !hidden.Contains(pc))
            {
                // Avoid Boolean encodings and the zero operands of decimal
                // constructors. A subtracted switch base is a numeric offset.
                bool switchBase = index + 2 < body.Count && body[index + 1].Code == Sub && body[index + 2].Code == Switch;
                if (!switchBase && n is >= -1 and <= 1) continue;
                if (n > int.MinValue) yield return new(method, pc, $"{n} -> {n - 1}", Constant: n - 1);
                if (n < int.MaxValue) yield return new(method, pc, $"{n} -> {n + 1}", Constant: n + 1);
                if (index + 1 < body.Count && body[index + 1].Code is Div or Div_un
                    && n is >= int.MinValue / 2 and <= int.MaxValue / 2)
                    yield return new(method, pc, $"{n} -> {2 * n}", Constant: 2 * n);
            }
            if (code == Call)
            {
                var callee = world.Resolve(method.M, MetadataTokens.EntityHandle(ins.Operand));
                if (FSharpMember(callee) && callee.Key is SeqModule + "ForAll" + SeqTest or SeqModule + "Exists" + SeqTest)
                    yield return new(method, pc, MethodName(callee.Key) == "Exists" ? "Seq.exists -> Seq.forall" :
                        "Seq.forall -> Seq.exists", SwapQuantifier: true);
                // A tag change is well-typed only if the payload also fits
                // the other case. Never invent a value for an unrelated arm.
                if (FSharpMember(callee) && callee.TypeArgs is [var ok, var error] && ok == error
                    && Short(callee.Key) is ResultType + "::NewOk" or ResultType + "::NewError")
                    yield return new(method, pc, MethodName(callee.Key) == "NewOk" ? "Ok -> Error" : "Error -> Ok", SwapResult: true);
                string? type = ComparisonType(callee);
                if (type == null) continue;
                string name = GenericComparison(callee) switch
                {
                    "bvslt" => "op_LessThan", "bvsle" => "op_LessThanOrEqual",
                    "bvsgt" => "op_GreaterThan", "bvsge" => "op_GreaterThanOrEqual",
                    "=" => "op_Equality", _ => MethodName(callee.Key)
                };
                string[] alternatives = name switch
                {
                    "op_LessThanOrEqual" => ["op_LessThan", "op_GreaterThanOrEqual"],
                    "op_GreaterThanOrEqual" => ["op_GreaterThan", "op_LessThanOrEqual"],
                    "op_LessThan" => ["op_LessThanOrEqual", "op_GreaterThan"],
                    "op_GreaterThan" => ["op_GreaterThanOrEqual", "op_LessThan"],
                    "op_Equality" => ["op_Inequality"], "op_Inequality" => ["op_Equality"], _ => []
                };
                foreach (string other in alternatives)
                    yield return new(method, pc, $"{type} {OperatorSymbol(name)} -> {OperatorSymbol(other)}", ComparisonOperator: other);
            }

            if (code is Ceq or Beq or Beq_s or Bne_un or Bne_un_s or Brtrue or Brtrue_s or Brfalse or Brfalse_s)
                yield return new(method, pc, $"negate {code}", Negate: true);
            string test = code switch
            {
                >= Cgt and <= Clt_un => InstructionSemantics.ComparisonOperator((int)code),
                >= Beq_s and <= Blt_un_s or >= Beq and <= Blt_un => InstructionSemantics.BranchOperator((int)code),
                _ => ""
            };
            if (test is "" or "=") continue;
            // Keep the signed or unsigned interpretation of the original comparison.
            string prefix = test[..3];
            var (boundary, reverse) = test[3..] switch
            {
                "lt" => ("le", "gt"), "gt" => ("ge", "lt"),
                "le" => ("lt", "ge"), "ge" => ("gt", "le"),
                _ => throw new Unsupported("unknown comparison " + test)
            };
            static string Symbol(string op) => op switch { "lt" => "<", "gt" => ">", "le" => "<=", _ => ">=" };
            foreach (var other in new[] { boundary, reverse })
                yield return new(method, pc, $"{code}: {Symbol(test[3..])} -> {Symbol(other)}", Test: prefix + other);
        }
    }

    List<Instruction> MutationBody(MethodRef method, bool scanOnly, bool switches = false)
    {
        var md = method.M.R.GetMethodDefinition(method.H);
        if (md.RelativeVirtualAddress == 0) throw new Unsupported("no IL body");
        var body = method.M.Pe.GetMethodBody(md.RelativeVirtualAddress);
        var frame = new Frame { Method = method, Il = body.GetILReader() };
        var code = Instructions(frame, annotated: false, forwardSwitches: switches, scanOnly: scanOnly)
            ?? throw new Unsupported(switches ? "backward switch in mutation target" : "switch in mutation target");
        if (switches) CheckSwitchTargets(code);
        return code;
    }

    bool MutationSignature(MethodRef method, bool spec, bool contracts = false)
    {
        var m = method.M;
        var md = m.R.GetMethodDefinition(method.H);
        var sig = md.DecodeSignature(new TypeText(m), null);
        // Body edits compare immutable data by value. Contract omissions
        // need no result comparator.
        bool Supported(string type) => contracts || type == "String" || PrimitiveRules.Integral(type)
            || world.Enums.TryGetValue(type, out var underlying) && PrimitiveRules.Integral(underlying)
            || RecordState(type) && ImmutableGraph(type)
            || OpenName(type) is ResultType or OptionType && TrySlotOf(type)?.Kind is 'V' or 'p'
                && FunctionalTypes(type).All(Payload);
        bool Payload(string type) => type == FSharpUnit && m.IsFSharp ||
            (ReferenceTuple(type) ? FunctionalTypes(type).All(Payload) : ImmutableGraph(type));
        return !sig.Header.IsInstance && sig.GenericParameterCount == 0
            && m.R.GetTypeDefinition(md.GetDeclaringType()).GetGenericParameters().Count == 0
            && (spec ? sig.ReturnType == "Boolean" : Supported(sig.ReturnType));
    }

    bool MutationHelper(Callee call, MethodRef target) =>
        !call.HasThis && call.Def is { } helper && helper.M == target.M && helper != target
        && DirectHelperBody(call) && call.MethodArgs.Length == call.Sig.GenericParameterCount
        && call.MethodArgs.All(t => !t.Contains('!') && !t.EndsWith('*') && !t.EndsWith('&'))
        && DeclaringType(helper) != "Prove"
        && !ExcludedMutationTrial(helper) && !helper.M.HasAttribute(helper.H, "ProveAttribute")
        && !TrustedContract(helper);

    List<Mutation> MutationSites(MethodRef method)
    {
        var m = method.M;
        if (!MutationSignature(method, false) || DeclaringType(method) == "Prove"
            || m.HasAttribute(method.H, "ProveAttribute") || m.HasAttribute(method.H, "ProveFailsAttribute")
            || m.HasAttribute(method.H, "EquivalentToAttribute") || TrustedContract(method)
            || m.HasAttribute(method.H, "ConcurrentProveAttribute") || m.HasAttribute(method.H, "AggregateAttribute") || m.HasAttribute(method.H, "StateMachineAttribute")
            || m.HasAttribute(method.H, "DecisionTableAttribute") || m.HasAttribute(method.H, "NoOverflowAttribute")
            || m.HasAttribute(method.H, "NoAllocAttribute") || m.HasAttribute(method.H, "NoEscapeAttribute") || m.HasOwnership(method.H))
            throw new Unsupported("expected a static scalar, immutable record or Result implementation without incompatible proof markers");

        // Restrict edits to the implementation. In particular an edit must
        // never alter an assumption, a contract or the loop induction domain.
        var body = MutationBody(method, false, switches: true);
        var contract = Contracts(method);
        if (contract.GuardEnd != 0 || contract.Has && contract.BlockEnd == 0)
            throw new Unsupported("mutation requires explicit Requires and Ensures");
        foreach (var ins in body)
        {
            if (ins.Target >= 0 && ins.Target <= ins.Pc)
                throw new Unsupported("loop in mutation target");
            if (ins.Code is Call or Callvirt or Newobj)
            {
                // The ordinary proof interpreter checks the contract, including
                // named predicates. Nothing in that block is an edit site.
                if (ins.Pc < contract.BlockEnd) continue;
                var c = world.Resolve(m, MetadataTokens.EntityHandle(ins.Operand));
                // External calls have one source of truth: the ordinary
                // interpreter. An unsupported operation cannot pass baseline.
                if (!c.Key.StartsWith(ContractType, StringComparison.Ordinal) &&
                    !c.Key.StartsWith("Prove::", StringComparison.Ordinal) &&
                    (c.Def?.M != m || TrustedContract(c.Def) || ins.Code == Call && MutationHelper(c, method) ||
                     ins.Code == Newobj && c.Def is { } ctor &&
                        (ClosureModelled(DeclaringType(ctor)) || RecordState(DeclaringType(ctor)) &&
                            (PlainSentinelCtor(m, c) || ImmutableGraph(DeclaringType(ctor)) &&
                             CopiesArguments(ctor, c.Sig.ParameterTypes.Length, false))) ||
                     ins.Code != Newobj && FieldGetter(c))) continue;
                throw new Unsupported("unsupported call in target: " + c.Key);
            }
            if (ins.Code == Ldsfld && (DecimalConstant(FieldName(m, ins.Operand)) != null ||
                ClosureModelled(FieldOwner(FieldName(m, ins.Operand))))) continue;
            if (ins.Code == Ldftn && world.Resolve(m, MetadataTokens.EntityHandle(ins.Operand)).Def is { } fn &&
                fn.M == m && IsGenerated(fn)) continue;
            if (ins.Code is Calli or Jmp or Ldsfld or Ldsflda or Stsfld or Stfld
                or Ldftn or Ldvirtftn or Ldc_r4 or Ldc_r8 or Conv_r4 or Conv_r8 or Conv_r_un)
                throw new Unsupported("unsupported mutation instruction " + ins.Code);
        }
        var implementation = body.Where(i => i.Pc >= contract.BlockEnd).ToList();
        var edits = Edits(method, implementation).Concat(FieldEdits(method, implementation))
            .Concat(ArgumentEdits(method, implementation)).Concat(LambdaEdits(method, implementation)).ToList();
        // A wrapper may have only literal edits. Adjacent argument values can
        // select the same behavior. Test the result without bypassing the call.
        if (contract.Has && implementation is [.., { Code: Call }, { Code: Ret } ret]
            && edits.All(edit => edit is { Constant: not null, LambdaOwner: null })
            && implementation.All(i => i.Target < 0 && i.SwitchTargets == null)
            && PrimitiveRules.DecimalInteger(world.Resolve(m, method.H).Sig.ReturnType, false))
            edits.Add(new(method, ret.Pc, "return -> 0", ZeroReturn: true));
        return edits;
    }

    sealed record TrialResult(string Message, Finding? Failure = null)
    {
        public bool Proved => Message == "proved";
        public Finding? Unconfirmed { get; init; }
        // Helpers the answer takes as pure, total and deterministic.
        public IReadOnlyList<string> Opaque { get; init; } = [];
        public IReadOnlyList<string> Trusted { get; init; } = [];
        public IReadOnlyList<TrustedAssume> Assumptions { get; init; } = [];
    }
    bool _mutationTrial;

    // Only used in fresh, failure-only trials from the loop entry.
    HashSet<(MethodRef Method, int Pc, string? What)>? _loopPrefixSites;

    static bool ExcludedMutationTrial(MethodRef method) =>
        method.M.HasAttribute(method.H, "ProveFailsAttribute") ||
        method.M.HasAttribute(method.H, "AggregateAttribute") || method.M.HasAttribute(method.H, "StateMachineAttribute") ||
        method.M.HasAttribute(method.H, "ConcurrentProveAttribute");

    TrialResult MutationTrial(Options options, Solver solver, MethodRef method, int width, Mutation? edit = null,
        bool compare = false, MethodRef? inline = null, OmittedEnsures? omit = null,
        HashSet<(MethodRef Method, int Pc, string? What)>? loopPrefixSites = null, bool anySignature = false, int aliasCase = 0,
        bool earlierApplied = false, BodyRetry? retry = null, int? plainTextLimit = null)
    {
        var assumed = new SortedSet<string>(StringComparer.Ordinal);
        var trusted = new SortedSet<string>(StringComparer.Ordinal);
        var assumptions = new HashSet<TrustedAssume>();
        void Include(TrialResult dependency)
        {
            assumed.UnionWith(dependency.Opaque);
            trusted.UnionWith(dependency.Trusted);
            assumptions.UnionWith(dependency.Assumptions);
        }
        Proof? proof = null;
        void CollectAssumptions()
        {
            if (proof == null) return;
            assumed.UnionWith(proof.OpaqueAssumptions);
            // Both kinds of trial use the ordinary trusted summaries.
            // Still verify their witnesses through the dependency checks.
            if (!options.StrengthenContracts)
                trusted.UnionWith(proof.TrustedContracts.Select(t => t.Key));
        }
        TrialResult Unresolved(string message) => new(message) { Opaque = [.. assumed], Trusted = [.. trusted] };
        try
        {
            solver.Budget.ThrowIfCancellationRequested();
            bool spec = method.M.HasAttribute(method.H, "ProveAttribute");
            bool task = options.MutateContracts && spec && AnyTaskResult(world.Resolve(method.M, method.H).Sig.ReturnType) != null;
            if ((!anySignature && !task && !MutationSignature(method, spec, options.MutateContracts)) || ExcludedMutationTrial(method))
                return new("requires a supported static contract or Boolean spec");
            proof = new Proof(world, width)
            {
                _mutation = edit, _compareMutation = compare, _comparisonConstant = edit?.Constant,
                _inlineMutationTarget = inline, _omitEnsures = omit,
                _loopPrefixSites = loopPrefixSites, _mutationTrial = true, AliasCase = aliasCase,
                Retry = retry, _plainTextLimit = plainTextLimit, _strengtheningTrial = options.StrengthenContracts
            };
            proof.RunSpec(method.M, method.H, solver, skipDeterminism: !options.MutateContracts && !spec && !anySignature);
            CollectAssumptions();
            // For a body difference we need concrete results. For a caller
            // proof, induction is valid and each summary and constructor is
            // checked below.
            // A proof holds once it holds each way its inputs can be one
            // another, so those ways run in turn below. A body difference
            // needs the one way.
            if (proof.Bound != null || compare && proof.AliasCases != 1 || proof.InterfaceChecks.Count != 0
                || proof.AssumesInvariant.Count != 0
                || !options.MutateContracts && (compare && proof.Relies.Count != 0 || proof._loopValues.Count != 0 || proof._loopMemory.Count != 0))
                return Unresolved("bounded proof, abstraction or unchecked dependencies");
            // A contract this proof relies on was proved against the original
            // body. Under an edit it counts only while its own method still
            // proves with the same edit. One that no longer does has noticed
            // the change, as the proof run would report.
            bool applied = proof._mutationApplied;
            if (!options.MutateContracts)
                foreach (var dependency in proof.Relies)
                {
                    // A mutation can make a previously unused contract reachable.
                    // Its original body must meet the promise before a failure
                    // can be attributed to the edit, even if both run the site.
                    var original = DependencyTrial(options, solver, dependency, width, null, inline);
                    Include(original);
                    if (!original.Proved)
                        return Unresolved($"unchecked dependency {dependency.Key}: {original.Message}");
                    if (edit == null) continue;
                    var verified = DependencyTrial(options, solver, dependency, width, edit, inline);
                    Include(verified);
                    if (verified.Message == NotApplied) continue;
                    applied = true;
                    if (verified.Proved) continue;
                    if (verified.Failure is { } broken)
                        return new($"breaks the contract of {dependency.Key}", broken) { Opaque = [.. assumed], Trusted = [.. trusted] };
                    return Unresolved($"unchecked dependency {dependency.Key}: {verified.Message}") with { Unconfirmed = verified.Unconfirmed };
                }
            // A later alias case can still execute this site. Check the
            // unchanged cases too, but never credit their failures to an edit.
            // A constructor must still prove when it never uses the omitted clause.
            bool trial = edit != null || (omit != null && !anySignature);
            if (trial && !applied && proof.AliasCases == 1)
                return new(NotApplied) { Opaque = [.. assumed], Trusted = [.. trusted] };
            if (options.MutateContracts)
                foreach (var dependency in proof.Relies)
                {
                    var verified = ContractBaseline(options, solver, dependency, width);
                    Include(verified);
                    if (!verified.Proved)
                        return Unresolved($"unchecked dependency {dependency.Key}: {verified.Message}");
                }
            // The proof took a type's objects as built by its constructors.
            foreach (string type in proof.AssumesInitialized)
            {
                var constructors = InitializerTrial(options, solver, type, width, method, omit);
                Include(constructors);
                if (!constructors.Proved) return constructors with { Opaque = [.. assumed], Trusted = [.. trusted] };
            }
            // A full Unicode category table per position can exhaust Z3
            // before it tries a printable boundary input. Re-run the same
            // bodies with a bounded all-ASCII domain, for witnesses only.
            bool boundary = edit?.Constant is > 2 and < 128;
            bool mixed = proof._shortScans.Count > 0;
            if (plainTextLimit == null && edit != null && !options.MutateContracts &&
                (retry != null || compare && (boundary || mixed && edit.Pair != null)) &&
                proof._hasScalarTable && proof._runePredicates.Count != 0)
            {
                int limit = boundary ? edit.Constant!.Value + 1 : mixed ? 2 : 128;
                var sample = MutationTrial(options, solver, method, width, edit, compare, inline,
                    anySignature: anySignature, aliasCase: aliasCase, earlierApplied: earlierApplied,
                    retry: retry == null ? null : new BodyRetry(retry.Candidates), plainTextLimit: limit);
                if (sample.Failure != null) return sample;
            }
            proof._compareScanResults?.Invoke();
            string result = proof.Check(options);
            // The answer carries the same assumptions as the proof run.
            CollectAssumptions();
            if (options.StrengthenContracts && proof.TrustedContracts.Any())
                return Unresolved("depends on [AssumeContract] " + string.Join(", ", proof.TrustedContracts.Select(t => t.Key).Order()));
            // A comparison also checks purity and safety. Those can fail on
            // unchanged code and cannot witness a difference in results.
            var failure = proof.Found.FirstOrDefault(f => f.Answer == "sat" && !f.UnderInvariant
                && (!compare || f.MutationDifference));
            if (plainTextLimit != null && (failure == null || !applied))
                return Unresolved("no plain text witness");
            // A weak postcondition can admit a failure the helper never
            // produces. Confirm the failing check with helper bodies, without
            // comparing both implementations or bypassing call-site checks.
            if (failure != null && edit != null && !options.MutateContracts && !compare &&
                proof.Relies.Any(d => !TrustedContract(d)))
            {
                if (retry != null)
                    return Unresolved("could not confirm the failure without helper summaries");
                var concrete = MutationTrial(options, solver, method, width, edit, inline: inline,
                    anySignature: anySignature, aliasCase: aliasCase, earlierApplied: earlierApplied,
                    retry: new BodyRetry(proof.Relies));
                Include(concrete);
                if (!concrete.Proved && concrete.Failure == null)
                    concrete = concrete with { Unconfirmed = failure };
                return concrete with { Opaque = [.. assumed], Trusted = [.. trusted], Assumptions = [.. assumptions] };
            }
            // A loop invariant can admit unreachable states. Look for a failure
            // from the entry state in a fresh trial. A successful prefix can
            // never establish that a clause is dispensable.
            if (loopPrefixSites != null) return new("loop prefix only", failure) { Opaque = [.. assumed], Trusted = [.. trusted] };
            if (omit != null && !proof.HasNestedLoops && failure == null && proof.Found.Count != 0)
            {
                var sites = proof.Found.Where(f => f.Answer == "sat" && f.UnderInvariant)
                    .Select(f => (f.At, f.Pc, f.Failure)).ToHashSet();
                if (sites.Count != 0)
                {
                    var prefix = MutationTrial(options, solver, method, width, omit: omit, loopPrefixSites: sites,
                        anySignature: anySignature, aliasCase: aliasCase);
                    Include(prefix);
                    failure = prefix.Failure;
                }
            }
            if (result == "proved")
            {
                // A trusted witness must hold on the whole promised domain.
                // Carry restrictions through helpers, even across cached trials.
                var sites = new TrustedAssumes();
                proof.CollectAssumes(sites);
                assumptions.UnionWith(sites.Own);
                assumptions.UnionWith(sites.Hidden);
                if (TrustedContract(method) && assumptions.Count != 0)
                    return Unresolved(TrustedAssume.InvalidWitness(method, assumptions));
                var coverage = new ProofCoverage();
                proof.CheckCoverage(coverage, -1);
                if (coverage.Diagnostics().FirstOrDefault(d => d.IsError) is { } issue)
                    return Unresolved(issue.Message);
                if (aliasCase + 1 < proof.AliasCases)
                {
                    var next = MutationTrial(options, solver, method, width, edit, compare, inline, omit, loopPrefixSites,
                        anySignature, aliasCase + 1, earlierApplied || applied);
                    Include(next);
                    return next with { Opaque = [.. assumed], Trusted = [.. trusted], Assumptions = [.. assumptions] };
                }
                if (trial && !earlierApplied && !applied)
                    return new(NotApplied) { Opaque = [.. assumed], Trusted = [.. trusted] };
            }
            return new(result, trial && !applied ? null : failure)
                { Opaque = [.. assumed], Trusted = [.. trusted], Assumptions = [.. assumptions] };
        }
        catch (OperationCanceledException) when (solver.Budget.IsCancellationRequested)
        {
            CollectAssumptions();
            return BudgetEnded(options) with { Opaque = [.. assumed], Trusted = [.. trusted] };
        }
        catch (Exception e) when (e is Unsupported or PossibleEscape or SolverFailure)
        {
            // RunSpec or Check may have used a helper before stopping.
            CollectAssumptions();
            return Unresolved("skipped: " + e.Message);
        }
    }

    // A thrown null dereference distinguishes the bodies only if the same
    // input reaches it safely and the original completes normally. Keep the
    // separate safety checks, including those shared by both executions.
    void CompareNullThrows(int mutantChecks, List<Return> original)
    {
        if (!_obligations.Any(o => o.NullThrow)) return;
        Cond returns = original.Aggregate(Cond.False, (path, ret) => _s.Or(path, ret.Path));
        Cond safe = _s.And(returns, DefinedExecution(mutantChecks));
        for (int index = 0; index < mutantChecks; index++)
        {
            var check = _obligations[index];
            if (!check.NullThrow) continue;
            Cond path = _s.And(safe, _s.And(DefinedExecution(0, index), check.Path));
            if (path.K == false) continue;
            (_comparisons ??= new()).Add(_obligations.Count, Comparison.MutationThrow);
            _obligations.Add(check with { Path = path, What = "differs from original: " + check.What });
        }
    }

    readonly List<(int Start, string Assertion, string Replacement)> _scanConditions = [];
    readonly Dictionary<string, bool> _shortScans = [];

    // For an inclusive range starting at zero, unsigned (last + 1) <= 2
    // forces last to be -1, 0 or 1. Outside the range each is neutral and
    // done is true. Expand both the result and the short-circuit guards,
    // including the prefix at the arbitrary index used for safety checks.
    string ShortScanSample(bool shortStores)
    {
        var sample = new System.Text.StringBuilder();
        foreach (var x in _s.Quantifiers)
        {
            string q = x.Q;
            // SequenceStringId copies a string over [0, length). Even a
            // two-character scan may build a longer diagnostic. Expand
            // these copies exactly on the short-message trial so the
            // solver need not find a model for quantified byte stores.
            if (shortStores && _storedTextPredicates.Contains(x.Name))
            {
                const int limit = 64;
                sample.Append($"(assert (bvule {x.Hi} (_ bv{limit} 32)))\n(assert (= {x.Name} (and");
                for (int i = 0; i < limit; i++) sample.Append($" (each_{q} (_ bv{i} 32))");
                sample.Append(")))\n");
                continue;
            }
            if (!_shortScans.TryGetValue(q, out bool canThrow))
            {
                sample.Append($"(assert (= {x.Name} {x.Real}))\n");
                continue;
            }
            string Each(int i) => $"(each_{q} (_ bv{i} 32))";
            string Done(int i) => canThrow ? $"(done_{q} (_ bv{i} 32))" : "true";
            string More(int i) => $"(and {Done(i)} {(x.Exists ? $"(not {Each(i)})" : Each(i))})";
            sample.Append($"(assert (bvule {x.Hi} (_ bv2 32)))\n")
                .Append($"(assert (= {x.Name} ({(x.Exists ? "or" : "and")} {Each(0)} {Each(1)})))\n")
                .Append($"(assert (= prior_{q} (and (=> (bvsgt {q} (_ bv0 32)) {More(0)}) (=> (bvsgt {q} (_ bv1 32)) {More(1)}))))\n");
            if (canThrow)
                sample.Append($"(assert (= complete_{q} (and {Done(0)} (=> {More(0)} {Done(1)}))))\n");
        }
        return sample.ToString();
    }

    // Freeing the scan's prefix and completion flags only adds paths.
    // Use this relaxation solely to rule out impossible cases.
    string WithoutScanConditions(string defs)
    {
        // Copy once, even when the two bodies contain dozens of scans.
        var relaxed = new System.Text.StringBuilder(defs.Length);
        int cursor = 0;
        foreach (var (start, assertion, replacement) in _scanConditions)
        {
            if (start < cursor || start > defs.Length || !defs.AsSpan(start).StartsWith(assertion, StringComparison.Ordinal))
                continue;
            relaxed.Append(defs, cursor, start - cursor).Append(replacement);
            cursor = start + assertion.Length;
        }
        return relaxed.Append(defs, cursor, defs.Length - cursor).ToString();
    }

    // One concrete failure settles a body-edit trial. Never transfer an
    // unsat answer from a restricted domain to a proof or equivalence check.
    Dictionary<int, (string Answer, string Model)>? MutationWitness(string defs, string inputs, IEnumerable<int> all, int seconds)
    {
        if (_scanConditions.Count > 0)
        {
            string relaxed = WithoutScanConditions(defs);
            // Try result differences before the many safety obligations
            // from both copies of a validator. Only a witness transfers.
            var sites = (_compareMutation ? all.Where(IsComparison) : all).ToList();
            Dictionary<int, (string Answer, string Model)> ScanFailures(string query)
            {
                if (sites.Count == 0) return [];
                var sample = Ask(query, sites, "(check-sat)", 1, inputs, out var failure);
                if (failure != null) throw new Unsupported(failure);
                return sample.Where(p => p.Value.Answer == "sat").ToDictionary();
            }
            // A two-character trial cannot distinguish longer limits. Use
            // the real quantifiers over repeated characters, allowing other
            // fields to be short. A miss ends only this restricted trial.
            if (PlainBoundary && _comparisonConstant is int boundary)
            {
                var lengths = new System.Text.StringBuilder();
                foreach (var name in _stringInputs)
                    lengths.Append($"(assert (or (= (str_len {name}) (_ bv1 32)) " +
                        $"(= (str_len {name}) (_ bv{boundary} 32)) (= (str_len {name}) (_ bv{boundary + 1} 32))))\n");
                var boundaryFailures = ScanFailures(QuantifiedDefinitions(defs) + lengths);
                if (boundaryFailures.Count != 0) return boundaryFailures;
                throw new Unsupported("no plain text boundary witness");
            }
            if (_storedTextPredicates.Count != 0 && ScanFailures(relaxed + ShortScanSample(true)) is { Count: > 0 } shortFailures)
                return shortFailures;
            string shortInputs = _plainTextLimit == 2
                ? string.Concat(_stringInputs.Select(name => $"(assert (bvule (str_len {name}) (_ bv2 32)))\n")) : "";
            var failures = ScanFailures(relaxed + shortInputs + ShortScanSample(false));
            if (failures.Count != 0) return failures;
            if (!_compareMutation) return null;

            // A changed length limit can only show up beyond the
            // two-character trial. Try printable inputs at the new limit
            // and one past it, allowing unrelated fields to be empty.
            // Keep every quantifier and use only concrete differences.
            if (_comparisonConstant is int n and > 2 and < 128 && _stringInputs.Count is > 0 and <= 4)
            {
                var limits = new System.Text.StringBuilder();
                foreach (var text in _stringInputs)
                {
                    limits.Append($"(assert (or (= (str_len {text}) (_ bv0 32)) (and");
                    ExactText(limits, text, new string('A', n));
                    limits.Append(") (and");
                    ExactText(limits, text, new string('A', n + 1));
                    limits.Append(")))\n");
                }
                failures = ScanFailures(QuantifiedDefinitions(defs) + limits);
                if (failures.Count != 0) return failures;
            }
            var weak = Ask(relaxed, all, "(check-sat)", 1, "", out var error);
            if (error != null) throw new Unsupported(error);
            var open = weak.Where(p => p.Value.Answer != "unsat").Select(p => p.Key).ToList();
            if (open.Count == 0) return weak;
            // In a comparison, a safety failure alone cannot witness a
            // difference. Leave it to the full search.
            var exact = Ask(QuantifiedDefinitions(defs), open, "(check-sat)", 1, inputs, out error);
            if (error != null) throw new Unsupported(error);
            foreach (var pair in exact) weak[pair.Key] = pair.Value;
            if (weak.All(p => p.Value.Answer == "unsat")) return weak;
            failures = exact.Where(p => IsComparison(p.Key) && p.Value.Answer == "sat").ToDictionary();
            if (failures.Count != 0) return failures;
        }
        else if (_stringInputs.Count > 1 && _s.Quantifiers.Count > 0 &&
            (_parses.Count > 0 || _quantifiedStringStore || _compareMutation && _sliceComparisons.Count > 0))
        {
            if (_compareMutation && _quantifiedStringStore && _textDiffs > 0)
            {
                // A different message must differ in length or at its
                // text_diff position. Instantiate the character stores
                // there, keeping the other predicates' own witnesses.
                // Only unsat transfers from these partial instances.
                var positions = Enumerable.Range(0, _textDiffs).Select(i => $"text_diff{i}");
                var tests = _s.Quantifiers.Select(x => x.Name).Except(_storedTextPredicates).ToHashSet();
                var instances = _s.QuantifierHints(path: tests, goals: tests, accesses: [])
                    + _s.QuantifierHints(path: _storedTextPredicates, goals: [], accesses: positions);
                var weak = Ask(defs + instances, all, "(check-sat)", QueryPlan.LocalSeconds(seconds), "", out var error);
                if (error != null) throw new Unsupported(error);
                if (weak.All(p => p.Value.Answer == "unsat")) return weak;
            }
            defs = QuantifiedDefinitions(defs);
            // Short inputs can expose a changed guard or a swap of two
            // interpolated fields without expanding all possible offsets.
            // A miss falls through to the unbounded proof.
            string shortTexts = string.Concat(_stringInputs.Select(n => $"(assert (= (str_len {n}) (_ bv1 32)))\n"));
            if (Try(shortTexts) is { } found) return found;
        }
        else if (_hasScalarTable && _stringInputs.Count != 0 && _s.Quantifiers.Count != 0 &&
            _s.Quantifiers.All(q => _runePredicates.Contains(q.Name)))
        {
            // Rune scans start at zero and each(i) includes the range
            // guard. Expand every possible position under the bound, keeping
            // the exact category table. A mixed pair can distinguish exists
            // from forall even when the contract excludes empty strings.
            foreach (string text in new[] { "\0", "A\0", "\u200bA" })
            {
                var sample = new System.Text.StringBuilder();
                foreach (var q in _s.Quantifiers)
                {
                    string op = q.Exists ? "or" : "and";
                    sample.Append($"(assert (bvule {q.Hi} (_ bv{text.Length} 32)))\n(assert (= {q.Name} ({op}");
                    for (int i = 0; i < text.Length; i++) sample.Append($" (each_{q.Q} (_ bv{i} 32))");
                    sample.Append(")))\n");
                }
                foreach (var name in _stringInputs)
                    for (int i = 0; i < text.Length; i++)
                        sample.Append($"(assert (= (str_byte {name} (_ bv{2 * i} 64)) #x{text[i] & 255:x2}))\n")
                            .Append($"(assert (= (str_byte {name} (_ bv{2 * i + 1} 64)) #x{text[i] >> 8:x2}))\n");
                if (Try(sample.ToString()) is { } found) return found;
            }
        }
        else if (_inputs is [{ Bits: 64 } first, { Bits: 64 } second] && _s.WideDivisors.Any())
        {
            // An interpolated error message can introduce text predicates.
            // Bind them to their exact meanings before accepting a witness.
            defs = QuantifiedDefinitions(defs);
            // For x/k < y/k, shifting either divisor is visible immediately
            // on one side of a bucket boundary. Keep all offset constraints.
            foreach (ulong k in _s.WideDivisors.Take(3))
                foreach (var (a, b) in new[] { (k - 1, k), (k, k), (0UL, k), (0UL, k - 1) })
                    if (Try($"(assert (= {first.Name} (_ bv{a} 64)))\n(assert (= {second.Name} (_ bv{b} 64)))\n")
                        is { } found) return found;
        }
        return null;

        Dictionary<int, (string Answer, string Model)>? Try(string sample)
        {
            var sites = (_compareMutation ? all.Where(IsComparison) : all).ToList();
            if (sites.Count == 0) return null;
            var trial = Ask(defs + sample, sites, ProductQuery.Check, 1, inputs, out var error);
            if (error != null) throw new Unsupported(error);
            var failures = trial.Where(p => p.Value.Answer == "sat").ToDictionary();
            return failures.Count == 0 ? null : failures;
        }
    }

    const string NotApplied = "mutation site was not executed symbolically";
    readonly Dictionary<(MethodRef, int, MethodRef?), TrialResult> _dependencyBaselines = new();
    readonly Dictionary<(MethodRef, int, MethodRef?), TrialResult> _editedDependencies = new();
    readonly HashSet<MethodRef> _dependencyTrials = [];

    // The proof of a method whose contract a body-mutation trial relies on,
    // with the same edit. Share subgraphs even when the edit was not applied.
    TrialResult DependencyTrial(Options options, Solver solver, MethodRef method, int width, Mutation? edit, MethodRef? inline)
    {
        var key = (method, width, inline);
        var cache = edit == null ? _dependencyBaselines : _editedDependencies;
        if (cache.TryGetValue(key, out var known)) return known;
        if (!_dependencyTrials.Add(method)) return new("recursive contract dependency");
        try
        {
            var result = MutationTrial(options, solver, method, width, edit, inline: inline, anySignature: true);
            cache[key] = result;
            return result;
        }
        finally { _dependencyTrials.Remove(method); }
    }

    // An initializer may itself depend on the omitted guarantee.
    readonly Dictionary<(MethodRef, int, OmittedEnsures?), TrialResult> _initializerTrials = new();

    // A copy constructor may assume that its input was initialized. Like
    // the proof driver, drop only its own edge and check every other ctor.
    TrialResult InitializerTrial(Options options, Solver solver, string type, int width, MethodRef caller, OmittedEnsures? omit)
    {
        var assumed = new SortedSet<string>(StringComparer.Ordinal);
        var trusted = new SortedSet<string>(StringComparer.Ordinal);
        var assumptions = new HashSet<TrustedAssume>();
        // The assumed type can belong to a dependency of either the caller or the target.
        if (world.Types.GetValueOrDefault(type) is not var (m, owner))
            return new("cannot resolve initializer type " + type);
        bool found = false;
        foreach (var h in m.R.GetTypeDefinition(owner).GetMethods())
        {
            var method = world.Resolve(m, h).RequireDefinition();
            if (!ChecksInitialization(method)) continue;
            found = true;
            if (method == caller) continue;
            var key = (method, width, omit);
            if (!_initializerTrials.TryGetValue(key, out var verified))
            {
                _initializerTrials[key] = new("recursive initializer dependency on " + type);
                verified = MutationTrial(options, solver, method, width, omit: omit, anySignature: true);
                _initializerTrials[key] = verified;
            }
            assumed.UnionWith(verified.Opaque);
            trusted.UnionWith(verified.Trusted);
            assumptions.UnionWith(verified.Assumptions);
            if (!verified.Proved)
                return new($"unchecked initializer {method.Key}: {verified.Message}") { Opaque = [.. assumed], Trusted = [.. trusted] };
        }
        if (!found) return new("no checkable initializer for " + type);
        return new("proved") { Opaque = [.. assumed], Trusted = [.. trusted], Assumptions = [.. assumptions] };
    }

    sealed record MutationRow(string method, int width, string site, SourceSpan? source, string change, string status,
        string message, List<string>? counterexample, string[] specs, string? detectedBy = null, string? failure = null,
        List<string>? killedBy = null, List<string>? unresolved = null, List<string>? opaqueAssumptions = null,
        List<string>? trustedContracts = null);

    // Direct specs must prove on the original. Try the others only after
    // those miss an edit, and leave out any that cannot judge it.
    IEnumerable<MutationRow> AnalyzeTarget(Options options, Solver solver, MethodRef method, int width,
        List<Mutation> edits, List<MethodRef> direct, List<MethodRef> indirect, List<ExcludedSpec> excludedSpecs,
        int laterBatches)
    {
        var inline = Contracts(method).Has ? method : null;
        var original = new SortedSet<string>(StringComparer.Ordinal);
        var trusted = new SortedSet<string>(StringComparer.Ordinal);
        if (solver.MemoryPressure) solver.ReleaseProcess();
        var baseline = MutationTrial(options, solver, method, width);
        original.UnionWith(baseline.Opaque);
        trusted.UnionWith(baseline.Trusted);
        // A caller can establish safety on a smaller domain than an
        // uncontracted helper. Still require every direct spec to prove.
        bool restricted = inline == null && baseline.Failure?.At == method &&
            (direct.Count != 0 || indirect.Count != 0);
        foreach (var spec in direct)
        {
            if (!baseline.Proved && !restricted) break;
            var check = MutationTrial(options, solver, spec, width, inline: inline);
            original.UnionWith(check.Opaque);
            trusted.UnionWith(check.Trusted);
            if (!check.Proved)
            {
                restricted = false;
                baseline = new(spec.Key + " " + check.Message);
            }
        }
        baseline = baseline with { Opaque = [.. original], Trusted = [.. trusted] };
        int workers = !baseline.Proved || solver.MemoryPressure ? 1 : ProofRules.WorkerCount(options.Jobs, edits.Count, false);
        int batches = laterBatches + 1 + (edits.Count - 1) / workers;
        double reserve = options.BudgetMs is int ms ? Math.Max(0, ms - (DateTime.Now - ProcessStart).TotalMilliseconds) / batches : 0;
        _expiredShares = 0;
        if (workers == 1)
            return CheckEdits(options, solver, method, width, edits, direct, indirect, excludedSpecs, baseline, restricted,
                laterBatches, reserve, 1);

        // Each worker owns a solver and all mutable proof/dependency state.
        // Only the verified baseline and deadline are shared. Collect results
        // by site so scheduling never determines the order of the report.
        var results = new (MutationRow Row, List<ExcludedSpec> Excluded, bool Partial)[edits.Count];
        int next = -1;
        // Release the baseline process before starting the workers. Once
        // a trial approaches its cap, finish this target with one worker.
        solver.ReleaseProcess();
        int reduce = 0;
        Parallel.For(0, workers, workerIndex =>
        {
            using var local = new Solver(options) { Budget = solver.Budget };
            var worker = new Proof(world, width);
            int index;
            while ((workerIndex == 0 || System.Threading.Volatile.Read(ref reduce) == 0) && (index = Interlocked.Increment(ref next)) < edits.Count)
            {
                List<ExcludedSpec> excluded = [];
                var row = worker.CheckEdits(options, local, method, width, [edits[index]], direct,
                    indirect, excluded, baseline, false, laterBatches, reserve, System.Threading.Volatile.Read(ref reduce) == 0 ? workers : 1,
                    edits.Count - index - 1).Single();
                results[index] = (row, excluded, worker._partialMutations);
                if (local.MemoryPressure) System.Threading.Volatile.Write(ref reduce, 1);
            }
        });
        _partialMutations |= results.Any(r => r.Partial);
        excludedSpecs.AddRange(results.SelectMany(r => r.Excluded).Distinct());
        return results.Select(r => r.Row);
    }

    // Each worker processes one edit at a time, including in parallel mode.
    int _expiredShares;

    IEnumerable<MutationRow> CheckEdits(Options options, Solver solver, MethodRef method, int width,
        List<Mutation> edits, List<MethodRef> direct, List<MethodRef> indirect, List<ExcludedSpec> excludedSpecs,
        TrialResult baseline, bool restricted, int laterBatches, double reserve, int workers, int queued = 0)
    {
        var inline = Contracts(method).Has ? method : null;
        var indirectChecks = new Dictionary<MethodRef, TrialResult>();
        var deadline = solver.Budget;
        foreach (var (index, edit) in edits.Index())
        {
            // Recalculate after each trial so unused time goes to later edits.
            // Cancellation interrupts the entire trial, including its queries.
            int batches = laterBatches + 1 + (queued + edits.Count - index - 1) / workers;
            if (options.BudgetMs is not int ms || batches == 1 || deadline.IsCancellationRequested)
            {
                yield return CheckEdit(edit);
                continue;
            }
            using var share = CancellationTokenSource.CreateLinkedTokenSource(deadline);
            // Let this trial use time saved by earlier batches. Reserve
            // each later batch's original share, or split the remaining
            // time equally if memory pressure has reduced parallelism.
            double left = ms - (DateTime.Now - ProcessStart).TotalMilliseconds;
            double available = left - (batches - 1) * Math.Min(reserve, left / batches);
            // Isolated slow edits should leave time for later ones. If
            // several in a row exhaust their share, let the next trial
            // use up to three shares to get through a costly confirmation.
            if (_expiredShares >= 3)
                available = Math.Max(available, Math.Min(left, 3 * left / batches));
            share.CancelAfter((int)Math.Max(1, available));
            solver.Budget = share.Token;
            MutationRow row;
            try { row = CheckEdit(edit); }
            finally { solver.Budget = deadline; }
            _expiredShares = share.IsCancellationRequested && row.status == "inconclusive" ? _expiredShares + 1 : 0;
            if (share.IsCancellationRequested)
            {
                // A later edit may need the same baseline. Don't reuse a timeout.
                indirectChecks.Clear();
                _dependencyBaselines.Clear();
                _initializerTrials.Clear();
                if (!deadline.IsCancellationRequested && row.status == "inconclusive")
                {
                    _partialMutations = true;
                    row = row with { message = "the edit's share of --budget ended" };
                }
            }
            yield return row;
        }

        MutationRow CheckEdit(Mutation edit)
        {
            // Each edit starts with the same caller set and assumptions.
            var callers = direct.ToList();
            var untried = new Queue<MethodRef>(indirect);
            _editedDependencies.Clear();
            var assumed = new SortedSet<string>(baseline.Opaque, StringComparer.Ordinal);
            var trusted = new SortedSet<string>(baseline.Trusted, StringComparer.Ordinal);
            TrialResult Trial(TrialResult trial)
            {
                assumed.UnionWith(trial.Opaque);
                trusted.UnionWith(trial.Trusted);
                return trial;
            }
            MutationRow Row(string status, string detail, Finding? witness = null, MethodRef? detector = null, string? failure = null)
                => new(method.Key, width, (edit.LambdaOwner == null ? "" : Short(edit.Method.Key) + " ") + $"IL_{edit.Pc:x4}",
                    edit.Method.M.SpanAt(edit.Method.H, edit.Pc), edit.Change, status,
                    restricted ? detail + ". Standalone original failed: " + baseline.Message : detail,
                    witness?.Inputs, callers.Concat(untried).Select(s => s.Key).ToArray(), detector?.Key, failure,
                    opaqueAssumptions: assumed.Count == 0 ? null : [.. assumed],
                    trustedContracts: trusted.Count == 0 ? null : [.. trusted]);
            if (!baseline.Proved && !restricted)
            {
                return Row("inconclusive", "original failed: " + baseline.Message);
            }
            // An edit that extends a scan can fail on its first extra read.
            // A safety violation in the edited method kills it directly.
            // Compare scalar returns to show both values. For structured
            // results the report only shows the inputs, already supplied
            // by the failing proof. Avoid a second proof over both bodies.
            var own = inline == null ? null : Trial(MutationTrial(options, solver, method, width, edit));
            if (own?.Failure is { } broken)
            {
                if (options.BudgetMs == null && broken.Failure?.StartsWith("breaks its Ensures", StringComparison.Ordinal) == true &&
                    PrimitiveRules.Integral(world.Resolve(method.M, method.H).Sig.ReturnType))
                {
                    var examples = Trial(MutationTrial(options, solver, method, width, edit, compare: true));
                    if (examples.Proved && !restricted) return Row("equivalent", "same result for every input");
                    if (examples.Failure is { } example) return Row("killed", example.Text, example, method, broken.Text);
                }
                return Row("killed", broken.Text, broken, method, broken.Text);
            }
            // A proven caller can kill the edit without comparing two
            // concrete executions of every helper. Its own failure supplies
            // the witness, even if a body comparison would be unsupported.
            string? unresolved = own is { Proved: false } ? own.Message : null;
            TrialResult? unconfirmed = own?.Unconfirmed != null ? own : null;
            // An indirect spec that fails or cannot run on the original
            // says nothing about an edit. Its own proof reports the failure.
            bool NextIndirect()
            {
                while (untried.TryDequeue(out var spec))
                {
                    if (!indirectChecks.TryGetValue(spec, out var check))
                        indirectChecks[spec] = check = MutationTrial(options, solver, spec, width, inline: inline);
                    if (check.Proved)
                    {
                        Trial(check);
                        callers.Add(spec);
                        return true;
                    }
                    if (solver.Budget.IsCancellationRequested)
                    {
                        unresolved = spec.Key + " " + check.Message;
                        return false;
                    }
                    var exclusion = new ExcludedSpec(method.Key, spec.Key, $"original failed (nint {width}): {check.Message}");
                    if (!excludedSpecs.Contains(exclusion)) excludedSpecs.Add(exclusion);
                }
                return false;
            }
            for (int i = 0; i < callers.Count || NextIndirect(); i++)
            {
                var spec = callers[i];
                var check = Trial(MutationTrial(options, solver, spec, width, edit, inline: inline));
                if (check.Failure is { } failure)
                    return Row("killed", failure.Text, failure, spec, failure.Text);
                // A spec that never runs the edit still proves with it.
                if (check.Unconfirmed != null) unconfirmed ??= check;
                if (!check.Proved && check.Message != NotApplied)
                    unresolved = spec.Key + " " + check.Message;
            }
            if (unconfirmed?.Unconfirmed is { } candidate)
                return Row("inconclusive", unconfirmed.Message, candidate,
                    failure: "Unconfirmed example from helper contracts: " + candidate.Text);
            var comparison = Trial(MutationTrial(options, solver, method, width, edit, compare: true));
            var witness = comparison.Failure;
            if (comparison.Proved && !restricted)
                return Row("equivalent", "same result for every input");
            string detail = witness?.Text ?? comparison.Message;
            if (unresolved != null) return Row("inconclusive", detail, witness, failure: unresolved);
            var outcome = witness == null || restricted && callers.Count == 0 ? Row("inconclusive", detail)
                : Row(callers.Count == 0 && inline == null ? "uncovered" : "survived", detail, witness);
            if (method.M.IsFSharp && outcome.status is "uncovered" or "survived")
                outcome = outcome with { message = outcome.message +
                    ". Only compiled calls were checked. For inlined helpers, rebuild with [<NoCompilerInlining>]." };
            return outcome;
        }
    }

    sealed record ExcludedSpec(string method, string spec, string reason);

    // Walk backwards from the implementation. Breadth first keeps direct
    // specs first and visits a shared caller only once, even through cycles.
    List<MethodRef> ReachingSpecs(MethodRef target, Dictionary<MethodRef, List<MethodRef>> callers,
        List<ExcludedSpec> excludedSpecs)
    {
        List<MethodRef> specs = [];
        var seen = new HashSet<MethodRef> { target };
        var pending = new Queue<MethodRef>();
        pending.Enqueue(target);
        while (pending.TryDequeue(out var method))
        {
            if (!callers.TryGetValue(method, out var parents)) continue;
            foreach (var caller in parents)
            {
                if (!seen.Add(caller)) continue;
                // A void safety spec can still lead to a Boolean detector.
                if (caller.M.HasAttribute(caller.H, "ProveAttribute"))
                {
                    if (ExcludedMutationTrial(caller))
                        excludedSpecs.Add(new(target.Key, caller.Key, "expected failure, state machine or concurrent spec"));
                    else if (!MutationSignature(caller, spec: true))
                        excludedSpecs.Add(new(target.Key, caller.Key, "requires a static, non-generic Boolean spec"));
                    else
                        specs.Add(caller);
                }
                pending.Enqueue(caller);
            }
        }
        return specs;
    }

    static readonly DateTime ProcessStart = System.Diagnostics.Process.GetCurrentProcess().StartTime;
    bool _partialMutations;

    TrialResult BudgetEnded(Options options)
    {
        _partialMutations = true;
        return new($"the {options.BudgetMs} ms --budget ended");
    }

    public int AnalyzeMutations(Options options, CancellationToken budget, CoverageIndex? coverage = null)
    {
        var m = world.Specs;
        var methods = m.R.MethodDefinitions.Select(h => world.Resolve(m, h).RequireDefinition()).ToArray();
        if (options.StrengthenContracts)
        {
            using var trials = new Solver(options) { Budget = budget };
            return StrengthenContracts(options, trials, methods);
        }
        bool SelectedKey(string key) => options.Only is not { } only ||
            only == MethodName(key) || only == Short(key) || only == key;
        bool Selected(MethodRef method) => SelectedKey(method.Key);
        // Only follow a named external contract when no local method matches.
        // Unfiltered scans and simple method names stay in the input assembly.
        bool external = options.MutateContracts && options.Only?.Contains("::", StringComparison.Ordinal) == true
            && !methods.Any(Selected);
        var callers = new Dictionary<MethodRef, List<MethodRef>>();
        List<string> errors = [];
        Callee? ResolveCall(MethodRef caller, EntityHandle token)
        {
            if (!external) return world.Resolve(m, token);
            var reference = World.ReadCall(m, token);
            // Only the selected IL references can supply targets. CallerSites
            // also needs builder Start calls to identify async callers.
            if (!SelectedKey(reference.Key))
                return reference.MethodArgs.Length == 1 && MethodName(reference.Key) == "Start"
                    ? world.Resolve(m, reference) : null;
            try { return ExternalContractCall(m, reference); }
            catch (Unsupported e)
            {
                string error = $"Could not resolve {reference.Key} called by {caller.Key}: {e.Message}";
                if (!errors.Contains(error)) errors.Add(error);
                return null;
            }
        }
        foreach (var spec in methods)
        {
            try
            {
                if (options.MutateContracts
                    ? !m.HasAttribute(spec.H, "ProveAttribute") && !Contracts(spec).Has
                    : m.R.GetMethodDefinition(spec.H).RelativeVirtualAddress == 0)
                    continue;
                if (!options.MutateContracts && !m.HasAttribute(spec.H, "ProveAttribute"))
                {
                    // Ordinary code only links a spec to the target. A call
                    // that cannot be resolved must not fail the whole run.
                    int rva = m.R.GetMethodDefinition(spec.H).RelativeVirtualAddress;
                    AddCallers(Calls(m, m.Pe.GetMethodBody(rva).GetILReader()).Select(c => c.Target?.Def));
                    continue;
                }
                var body = MutationBody(spec, true);
                if (options.MutateContracts && m.HasAttribute(spec.H, "ProveAttribute") &&
                    AnyTaskResult(world.Resolve(m, spec.H).Sig.ReturnType) != null)
                {
                    // Calls in MoveNext belong to the source method. Keep
                    // the kickoff as the proof entry point for the trial.
                    var frame = CreateFrame(spec, [], System.Collections.Immutable.ImmutableDictionary<int, string>.Empty);
                    body = Instructions(frame, annotated: true, forwardSwitches: true)
                        ?? throw new Unsupported("unsupported task body");
                    AsyncEntry(ref frame, ref body);
                }
                AddCallers(body.Where(i => i.Code is Call or Callvirt || !options.MutateContracts && i.Code == Newobj)
                    .Select(i => ResolveCall(spec, MetadataTokens.EntityHandle(i.Operand))?.Def));

                void AddCallers(IEnumerable<MethodRef?> called)
                {
                    foreach (var target in called.Distinct())
                    {
                        if (target == null || target.M != m && !(external && Selected(target))) continue;
                        if (!callers.TryGetValue(target, out var list)) callers[target] = list = [];
                        list.Add(spec);
                    }
                }
            }
            catch (Unsupported e) { errors.Add($"Could not scan {spec.Key}: {e.Message}"); }
        }
        using var solver = new Solver(options) { Budget = budget };
        if (options.MutateContracts)
            return AnalyzeContractMutations(options, solver, methods, callers, errors, Selected, external ? ResolveCall : null);
        var targets = methods.Where(t => Selected(t) && (coverage == null || coverage.For(t) != null)).ToArray();
        var names = targets.Select(t => (DeclaringType(t), MethodName(t.Key))).ToHashSet();
        var rules = new Dictionary<MethodRef, List<MethodRef>>();
        foreach (var spec in methods)
        {
            if (m.HasAttribute(spec.H, "ProveFailsAttribute") ||
                !m.Attribute(spec.H, "StateMachineAttribute", out string? name) ||
                name == null || !names.Contains((DeclaringType(spec), name))) continue;
            try
            {
                var owner = m.R.GetTypeDefinition(m.R.GetMethodDefinition(spec.H).GetDeclaringType());
                var args = world.Resolve(m, spec.H).Sig.ParameterTypes;
                if (args.Length is < 1 or > 3) throw new Unsupported("invalid workflow rule signature");
                // Filter unrelated rules before resolving. A matching rule must
                // still select one definition across all overloads.
                string? command = args.Length == 3 ? args[1] : null;
                if (options.Only != null && !targets.Any(t =>
                    DeclaringType(t) == DeclaringType(spec) && MethodName(t.Key) == name &&
                    world.Resolve(m, t.H).Sig.ParameterTypes is [var state, var input] &&
                    state == args[0] && (command == null || command == input))) continue;
                var target = ResolveTransition(m, owner, name, args[0], command).RequireDefinition();
                if (!rules.TryGetValue(target, out var list)) rules[target] = list = [];
                list.Add(spec);
            }
            catch (Unsupported e) { errors.Add($"Could not resolve {spec.Key}: {e.Message}"); }
        }
        List<MutationRow> rows = [];
        List<ExcludedSpec> excludedSpecs = [];
        List<(MethodRef Method, List<Mutation> Edits, MethodRef[] Workflow)> planned = [];
        foreach (var method in targets)
        {
            List<Mutation> edits;
            var workflow = rules.GetValueOrDefault(method)?.ToArray() ?? [];
            try { edits = workflow.Length > 0 ? GuardEdits(method) : MutationSites(method); }
            catch (Unsupported e)
            {
                if (options.Only != null) errors.Add(method.Key + ": " + e.Message);
                continue;
            }
            if (edits.Count == 0 && options.Only != null) errors.Add(method.Key + ": no supported edits");
            if (edits.Count != 0) planned.Add((method, edits, workflow));
        }
        var widths = options.Widths.Distinct().ToArray();
        int Batches(int count) => 1 + (count - 1) / options.Jobs;
        int remaining = planned.Sum(t => Batches(t.Edits.Count)) * widths.Length;
        foreach (var (method, edits, workflow) in planned)
        {
            var specs = workflow.Length == 0 ? ReachingSpecs(method, callers, excludedSpecs) : [];
            var direct = specs.Where(s => callers[method].Contains(s)).ToList();
            foreach (int width in widths)
            {
                remaining -= Batches(edits.Count);
                rows.AddRange(workflow.Length > 0 ? AnalyzeWorkflow(options, solver, method, width, edits, workflow)
                    : AnalyzeTarget(options, solver, method, width, edits, direct, specs.Except(direct).ToList(), excludedSpecs, remaining));
            }
        }
        if (rows.Count == 0 && errors.Count == 0) errors.Add("No matching implementation with supported mutations");
        bool ok = !_partialMutations && errors.Count == 0 && rows.All(r => r.status is "killed" or "equivalent" && r.unresolved is not { Count: > 0 });
        var counts = rows.GroupBy(r => r.status).ToDictionary(g => g.Key, g => g.Count());
        var report = new { expectationsMet = ok, partial = _partialMutations, errors, excludedSpecs, counts, mutations = rows };
        if (coverage != null)
        {
            coverage.MutationReport = report;
            foreach (var group in rows.GroupBy(r => r.method))
            {
                int Count(string status) => group.Count(r => r.status == status);
                coverage.MutationScores[group.Key] = new(Count("killed"), Count("survived"), Count("uncovered"),
                    Count("equivalent"), Count("inconclusive"));
            }
            if (!options.Json)
            {
                foreach (string error in errors) Console.WriteLine("Mutation analysis: " + error);
                if (_partialMutations) Console.WriteLine("Mutation analysis incomplete: budget expired.");
                // The combined text report has no individual row for a kill.
                foreach (var group in rows.GroupBy(r => r.method))
                {
                    void Conditions(string kind, IEnumerable<string> names)
                    {
                        var used = names.Distinct().Order(StringComparer.Ordinal).ToArray();
                        if (used.Length != 0)
                            Console.WriteLine($"Mutation results for {group.Key} conditional on {kind} " + string.Join(", ", used));
                    }
                    Conditions("[AssumeContract]", group.SelectMany(r => r.trustedContracts ?? []));
                    Conditions("pure, total, deterministic", group.SelectMany(r => r.opaqueAssumptions ?? []));
                }
                foreach (var row in rows.Where(r => r.status == "survived"))
                    Console.WriteLine($"Survived: {row.method} ({row.width}-bit) {row.site} {row.change}");
            }
        }
        else if (options.Json)
            Console.WriteLine(JsonSerializer.Serialize(report));
        else
        {
            foreach (string error in errors) Console.WriteLine(error);
            foreach (var exclusion in excludedSpecs)
                Console.WriteLine($"excluded {exclusion.spec} for {exclusion.method} ({exclusion.reason})");
            foreach (var r in rows)
            {
                Console.WriteLine($"{r.status}  {r.method} (nint {r.width}) {r.site} {r.change}");
                if (r.source is { } src) Console.WriteLine($"    {src.file}({src.line},{src.column})");
                Console.WriteLine("    " + r.message);
                if (r.status == "survived") Console.WriteLine("    still proved: " +
                    (r.specs.Length == 0 ? "the method's own contract" : string.Join(", ", r.specs)));
                if (r.unresolved != null)
                    foreach (string reason in r.unresolved) Console.WriteLine("    unresolved " + reason);
                if (r.killedBy != null)
                    foreach (string rule in r.killedBy) Console.WriteLine("    detected by " + rule);
                else if (r.detectedBy != null) Console.WriteLine($"    detected by {r.detectedBy}");
                if (r.failure != null && r.failure != r.message) Console.WriteLine("    " + r.failure);
                if (r.trustedContracts != null)
                    Console.WriteLine("    conditional on [AssumeContract] " + string.Join(", ", r.trustedContracts));
                if (r.opaqueAssumptions != null)
                    Console.WriteLine("    conditional on pure, total, deterministic " + string.Join(", ", r.opaqueAssumptions));
                if (r.status == "uncovered") Console.WriteLine("    no eligible [Prove] callers found through compiled calls in this assembly");
            }
            Console.WriteLine($"{rows.Count} mutations: " + string.Join(", ", counts.Select(c => $"{c.Value} {c.Key}")));
        }
        return ok ? 0 : 1;
    }
}
