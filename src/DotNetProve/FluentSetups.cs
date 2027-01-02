using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    const string Setup = "Prove::Setup(String)Void";
    const string SetupSequence = "Prove::SetupSequence(String[])Void";
    static bool SetupMarker(string key) => key is Setup or SetupSequence;
    static bool Matcher(string key) => Short(key) is "Prove::Any" or "Prove::Between" or "Prove::Matching";

    internal sealed record ArgumentPattern(string Type, Val? Low = null, Val? High = null, DelegateV? Predicate = null);
    internal sealed record SetupStep(MethodRef Target, Val[] Arguments, string Result, bool Async,
        Val? Value = null, DelegateV? Predicate = null, DelegateV? Factory = null,
        string? Exception = null, DelegateV? ThrowIf = null)
    {
        public bool HasResponse => Value != null || Predicate != null || Factory != null ||
            Exception != null && ThrowIf == null;
    }
    sealed record Plan(SetupStep[] Steps, bool Ordered, int Cursor, MethodRef Owner, int Pc);

    readonly HashSet<int> _matchers = [];
    readonly Dictionary<int, (MethodRef Target, string Name)> _setupCalls = [];
    readonly HashSet<MethodRef> _setupTargets = [];
    readonly Dictionary<MethodRef, List<Plan>> _plans = [];
    readonly Dictionary<string, ImmutableDictionary<ulong, SetupStep>> _responses = [];

    bool Configured(Callee call) => call.CallTarget is { } target && _setupTargets.Contains(target);

    void PrepareSetups(Module m, List<Instruction> code, List<ContractInstruction>? operands)
    {
        bool setup = code.Any(i => i.Call != null && SetupMarker(i.Call));
        bool patterns = code.Any(i => i.Call != null && Matcher(i.Call));
        if (!setup && !patterns) return;
        // A caller must never reuse an Ensures established with proof-local responses.
        if (setup && Contracts(_self).Has)
            throw new Unsupported("put setups in a separate spec without a reusable contract");
        operands ??= ArgumentOperands(m, code);
        HashSet<int> conditions = [];
        for (int i = 0; i < code.Count; i++)
        {
            if (code[i].Call is not { } key) continue;
            if (Short(key) == "Prove::ThrowsWhen") conditions.Add(i);
            if (Short(key) == "Prove::Returns" && conditions.Count != 0)
            {
                // The guard must supply the receiver on every path into Returns.
                // Its value argument may itself branch or construct a delegate.
                int start = OperandStart(operands, i, 0);
                int first = code.FindIndex(x => x.Pc == start);
                if (first > 0 && !code.Any(x => x.Target == start || x.SwitchTargets?.Contains(start) == true))
                    conditions.Remove(first - 1);
            }
            if (Short(key) is "Prove::Returns" or "Prove::Throws" &&
                (i + 1 >= code.Count || code[i + 1].Call != Setup &&
                    code[i + 1].Code is not (ILOpCode.Stelem_ref or ILOpCode.Stelem)))
                throw new Unsupported("put responses directly in Setup or SetupSequence");
            if (!SequenceStep(key) && !ArgumentMarker(key)) continue;
            var call = World.ReadCall(m, MetadataTokens.EntityHandle(code[i].Operand));
            if (patterns)
            {
                // A wildcard must be the complete operand, never the input of
                // arithmetic, a local assignment or an ordinary application call.
                int end = i;
                foreach (var _ in call.MethodArgs)
                {
                    if (end <= 0) break;
                    if (code[end - 1].Call is { } marker && Matcher(marker) &&
                        !code.Any(x => x.Target == code[end].Pc || x.SwitchTargets?.Contains(code[end].Pc) == true))
                        _matchers.Add(code[end - 1].Pc);
                    int start = OperandStart(operands, end, 0);
                    end = code.FindIndex(x => x.Pc == start);
                }
            }
            if (!setup || !SequenceStep(key) || _argumentChecks.ContainsKey(code[i].Pc)) continue;
            int literal = ArgumentStart(code, operands, i, call);
            string name = m.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(code[literal].Operand)));
            var target = Observe(name).Target;
            var signature = World.ReadCall(target.M, target.H).Signature;
            if (!signature.ParameterTypes.SequenceEqual(call.MethodArgs) ||
                call.MethodArgs.Any(t => t is not ("Int32" or "Boolean")) || call.MethodArgs.Length > 4)
                throw new Unsupported("Prove.Setup needs matching int or bool arguments for " + name);
            _setupCalls.Add(code[i].Pc, (target, name));
            if (_setupTargets.Add(target) && signature.ReturnType is not ("Int32" or "Boolean"))
                CheckAsyncSetupTarget(target);
        }
        if (conditions.Count != 0)
            throw new Unsupported("follow ThrowsWhen with Returns for the normal path");
    }

    // A setup bypasses MoveNext, including Requires and any if-throw
    // preconditions preceding EndContractBlock in the generated body.
    void CheckAsyncSetupTarget(MethodRef target)
    {
        var m = target.M;
        bool kickoff = m.HasAttribute(target.H, "AsyncStateMachineAttribute");
        int rva = m.R.GetMethodDefinition(target.H).RelativeVirtualAddress;
        if (rva == 0) return;
        foreach (var (call, _) in Calls(m, m.Pe.GetMethodBody(rva).GetILReader()))
        {
            if (call == null || !(BuilderCall(call, "Start") ||
                Short(call.Key) == CompilerServices + "AsyncValueTaskMethodBuilder`1::Start")) continue;
            if (call.MethodArgs is not [var type] || world.ByKey(OpenName(type) + "::MoveNext()Void") is not { } move ||
                move.M != m || Clauses(move).Any(c => c.Clause is "Requires" or "EndContractBlock"))
                throw new Unsupported("cannot check async state machine preconditions for " + target.Key);
            kickoff = false;
        }
        if (kickoff) throw new Unsupported("cannot inspect async setup target " + target.Key);
    }

    Val CallArgument(Val value, string type, bool patterns)
    {
        if (value.Pattern == null) return StoreTo(value, CallSlot(type));
        if (!patterns || value.Pattern.Type != type) throw new Unsupported("invalid call matcher");
        return value;
    }

    Cond ArgumentsMatch(State st, Frame f, Val[] actual, Val[] expected, Cond active)
    {
        Cond same = Cond.True;
        for (int i = 0; i < actual.Length; i++)
        {
            var value = actual[i];
            var match = expected[i].Pattern switch
            {
                null => _s.Compare("=", value, expected[i]),
                { Predicate: { } d } => EvaluateSetupPredicate(d, value, _s.And(active, st.Path), st, f, st.Pc),
                { Low: { } low, High: { } high } => _s.And(_s.Compare("bvsle", low, value), _s.Compare("bvsle", value, high)),
                _ => Cond.True
            };
            same = _s.And(same, match);
        }
        return same;
    }

    // Run proof-only callbacks outside the application's handlers. A model
    // error must never be mistaken for a configured exception.
    List<Return> SetupResults(DelegateV callback, Val[] values, Cond path, State st, Frame f, int pc)
    {
        var previous = _catchSite;
        _catchSite = null;
        try
        {
            return Run(callback.Fn, DelegateArgs(callback, values), [], path, st.Mem,
                lambdaEntry: f.Pass is { After: true } ? f.Pass.Entry : f.LambdaEntry,
                checks: f.ChecksAt(st.Pc), trackPoints: f.TracksAt(pc));
        }
        finally { _catchSite = previous; }
    }

    Cond EvaluateSetupPredicate(DelegateV predicate, Val value, Cond range, State st, Frame f, int pc) =>
        PredicateResult(SetupResults(predicate, [value], range, st, f, pc));

    List<Return> EvaluateSetupCallback(DelegateV callback, Val[] args, State st, Frame f, int pc, string marker)
    {
        var results = SetupResults(callback, args, st.Path, st, f, pc);
        Oblige(st, results.Aggregate(Cond.False, (p, r) => _s.Or(p, r.Path)),
            marker + " callback did not produce a result", f.Method, pc);
        return results;
    }

    // Proof callbacks must not mutate the client or discard inputs with Assume.
    DelegateV SetupCallback(Val value)
    {
        var d = value.Del ?? throw new Unsupported("use a direct lambda in Matching, ThrowsWhen or Returns");
        var method = d.Fn;
        var md = method.M.R.GetMethodDefinition(method.H);
        if (md.RelativeVirtualAddress == 0) throw new Unsupported("missing setup callback body");
        var body = method.M.Pe.GetMethodBody(md.RelativeVirtualAddress);
        var code = Instructions(new Frame { Method = method, Il = body.GetILReader() }, false, forwardSwitches: true);
        if (code == null || body.ExceptionRegions.Length != 0 || code.Any(x => x.Target >= 0 && x.Target <= x.Pc ||
            x.Code == ILOpCode.Ldfld && !ClosureModelled(FieldOwner(FieldName(method.M, x.Operand))) ||
            x.Code is not (ILOpCode.Nop or ILOpCode.Ret or ILOpCode.Dup or ILOpCode.Pop or ILOpCode.Ldfld
                or >= ILOpCode.Ldarg_0 and <= ILOpCode.Ldarg_s or ILOpCode.Ldarg
                or ILOpCode.Ldloc_s or ILOpCode.Ldloc or ILOpCode.Stloc_s or ILOpCode.Stloc
                or >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4
                or >= ILOpCode.Br_s and <= ILOpCode.Blt_un
                or >= ILOpCode.Add and <= ILOpCode.Mul or >= ILOpCode.And and <= ILOpCode.Not
                or >= ILOpCode.Ceq and <= ILOpCode.Clt_un)))
            throw new Unsupported("use a pure scalar expression in Matching, ThrowsWhen or Returns");
        return d;
    }

    DelegateV ArgumentCallback(SetupStep step, Val value, string[] inputs, string result, string marker)
    {
        var parameters = World.ReadCall(step.Target.M, step.Target.H).Signature.ParameterTypes;
        var callback = SetupCallback(value);
        var signature = World.ReadCall(callback.Fn.M, callback.Fn.H).Signature;
        if (!parameters.SequenceEqual(inputs) || !parameters.SequenceEqual(signature.ParameterTypes) ||
            signature.ReturnType != result)
            throw new Unsupported(marker + " callback must take the exact arguments of " + step.Target.Key);
        return callback;
    }

    bool SetupException(Module m, EntityHandle token, string[] types)
    {
        // The decoded name alone cannot distinguish a local namesake from
        // the runtime exception whose inheritance determines catch dispatch.
        string type = types[0];
        if (!SupportedException(type) || token.Kind != HandleKind.MethodSpecification) return false;
        var spec = m.R.GetMethodSpecification((MethodSpecificationHandle)token);
        var signature = m.R.GetBlobReader(spec.Signature);
        if (signature.ReadSignatureHeader().Kind != SignatureKind.MethodSpecification ||
            signature.ReadCompressedInteger() != types.Length || signature.ReadByte() != (byte)SignatureTypeKind.Class)
            return false;
        var handle = signature.ReadTypeHandle();
        // The typed ThrowsWhen overloads put scalar argument types after the exception.
        for (int i = 1; i < types.Length; i++)
            if (signature.ReadSignatureTypeCode() is not (SignatureTypeCode.Boolean or SignatureTypeCode.Int32))
                return false;
        return signature.RemainingBytes == 0 && (FrameworkType(m, handle, type) || ZeroCancellationType(m, handle, type));
    }

    bool FluentMarker(Callee call, EntityHandle token, State st, Frame f)
    {
        string key = call.Key;
        if (!key.StartsWith("Prove::", StringComparison.Ordinal)) return false;
        int pc = st.Pc;
        bool step = f.Root && SequenceStep(key) && _setupCalls.ContainsKey(pc);
        if (!step && !SetupMarker(key) && !Matcher(key) && Short(key) is not ("Prove::Returns" or "Prove::Throws" or "Prove::ThrowsWhen"))
            return false;
        if (!f.Root || _deterministic || _equivalentTo != null || _rules != null ||
            !(_self.M.HasAttribute(_self.H, "ProveAttribute") || _self.M.HasAttribute(_self.H, "ProveFailsAttribute")))
            throw new Unsupported("place setups and matchers directly inside a sequential proof");
        RequireSequentialCall(f);
        if (Matcher(key))
        {
            if (!_matchers.Contains(pc)) throw new Unsupported("put matchers directly in a call pattern");
            string type = call.MethodArgs is [var t] ? t : "Int32";
            if (type is not ("Int32" or "Boolean")) throw new Unsupported("match int or bool arguments");
            ArgumentPattern pattern;
            if (Short(key) == "Prove::Between")
            {
                var high = TakeAsync(st);
                pattern = new(type, TakeAsync(st), high);
            }
            else pattern = new(type, Predicate: Short(key) == "Prove::Matching" ? SetupCallback(TakeAsync(st)) : null);
            st.Stack.Add(Smt.Const(0, 32) with { Pattern = pattern });
        }
        else if (step)
        {
            var (target, name) = _setupCalls[pc];
            var args = new Val[call.MethodArgs.Length];
            for (int i = args.Length - 1; i >= 0; i--)
                args[i] = CallArgument(TakeAsync(st), call.MethodArgs[i], patterns: true);
            var literal = TakeAsync(st);
            if (LiteralText(literal) != name) throw new Unsupported("setup targets must be literal names");
            var type = World.ReadCall(target.M, target.H).Signature.ReturnType;
            string? result = TaskResult(type) ?? (type switch
            {
                ValueTaskType + "`1<Int32>" => "Int32",
                ValueTaskType + "`1<Boolean>" => "Boolean",
                _ => null
            });
            if ((result ?? type) is not ("Int32" or "Boolean"))
                throw new Unsupported("setup needs an int or bool result, optionally awaited");
            st.Stack.Add(literal with { Response = new(target, args, result ?? type, result != null) });
        }
        else if (SetupMarker(key))
        {
            RegisterPlan(st, f, key == SetupSequence, TakeAsync(st));
        }
        else
        {
            bool throws = Short(key) == "Prove::Throws";
            var value = throws ? null : TakeAsync(st);
            var literal = TakeAsync(st);
            if (literal.Response is not { HasResponse: false } response || call.MethodArgs is not [.., var type])
                throw new Unsupported("attach one response to Prove.Call");
            if (throws || Short(key) == "Prove::ThrowsWhen")
            {
                if (response.ThrowIf != null) throw new Unsupported("follow one ThrowsWhen with Returns");
                if (!SetupException(f.Method.M, token, call.MethodArgs))
                    throw new Unsupported("unsupported setup exception " + call.MethodArgs[0]);
                var inputs = call.MethodArgs.Length == 1
                    ? Enumerable.Repeat("Int32", response.Arguments.Length).ToArray()
                    : call.MethodArgs[1..];
                response = response with
                {
                    Exception = call.MethodArgs[0],
                    ThrowIf = throws ? null : ArgumentCallback(response, value!, inputs, "Boolean", "ThrowsWhen")
                };
            }
            else if (type != response.Result) throw new Unsupported("wrong setup result type for " + response.Target.Key);
            // The existing Returns<T>(Func<T,bool>) constrains the result.
            // Factory overloads have one type per argument plus the result.
            else if (call.MethodArgs.Length > 1)
            {
                response = response with { Factory = ArgumentCallback(response, value!, call.MethodArgs[..^1], type, "Returns") };
            }
            else if (value!.Del != null) response = response with { Predicate = SetupCallback(value) };
            else response = response with { Value = StoreTo(value, CallSlot(type)) };
            st.Stack.Add(literal with { Response = response });
        }
        return true;
    }

    void SaveResponse(string before, string after, ulong index, SetupStep response)
    {
        var slots = _responses.GetValueOrDefault(before) ?? ImmutableDictionary<ulong, SetupStep>.Empty;
        _responses[after] = slots.SetItem(index, response);
    }

    void RegisterPlan(State st, Frame f, bool ordered, Val argument)
    {
        SetupStep[] steps;
        if (!ordered && argument.Response != null) steps = [argument.Response];
        else if (ordered && argument.Strings is { Region: >= 0, Length.K: { } length } array &&
            Smt.NullOf(argument).K == false && _responses.TryGetValue(st.Mem[array.Region], out var slots) &&
            length > 0 && length == (ulong)slots.Count)
            steps = slots.OrderBy(p => p.Key).Select(p => p.Value).ToArray();
        else throw new Unsupported("supply Prove.Call responses directly to Setup or SetupSequence");
        if (steps.Any(s => s.ThrowIf != null && !s.HasResponse))
            throw new Unsupported("follow ThrowsWhen with Returns for the normal path");
        if (steps.Any(s => !s.HasResponse))
            throw new Unsupported("each setup needs Returns or Throws");
        // RunTaskBody visits a site once per incoming path. Each visit
        // captures its own arguments and responses in a fresh cursor region.
        var targets = steps.Select(s => s.Target).ToArray();
        if (!_plans.TryGetValue(targets[0], out var variants))
        {
            variants = [];
            foreach (var target in targets.Distinct())
                if (!_plans.TryAdd(target, variants)) throw new Unsupported("use one SetupSequence per target without other setups");
        }
        else
        {
            var first = variants[0];
            if (first.Owner != f.Method || first.Ordered != ordered ||
                ordered && (first.Pc != st.Pc || !first.Steps.Select(s => s.Target).SequenceEqual(targets)))
                throw new Unsupported("use one SetupSequence per target without other setups");
            var active = ActivePlans(variants, st.Mem);
            if (active.Any(p => p.Pc == st.Pc))
                throw new Unsupported("declare each setup once before calling the target");
            if (active.Count != 0) CheckAlternatives(st, f, steps[0], active);
        }
        var plan = new Plan(steps, ordered, ModelRegion("setup cursor", 4), f.Method, st.Pc);
        variants.Add(plan);
        st.Mem = StoreMem(st.Mem, plan.Cursor, Smt.Const(0, 64), Smt.Const(1, 32), 4);
        if (ordered) _checkPaths[st.Pc] = _s.Or(_checkPaths[st.Pc], st.Path);
        string marker = ordered ? "Prove.SetupSequence" : "Prove.Setup";
        RuntimeContract(f, st, st.Pc, "callSetup", marker,
            marker + " supplies responses for " + string.Join(", ", steps.Select(s => Short(s.Target.Key))));
    }

    // Different Setup sites are alternatives. Visits to the same site on
    // separate async paths are variants, only one of which may be in scope.
    static List<Plan> ActivePlans(List<Plan> variants, ImmutableDictionary<int, string> memory)
    {
        List<Plan> active = [];
        foreach (var plan in variants)
        {
            if (!memory.ContainsKey(plan.Cursor)) continue;
            if (active.Any(p => p.Pc == plan.Pc)) throw new Unsupported("different setup responses meet");
            active.Add(plan);
        }
        return active;
    }

    void CheckAlternatives(State st, Frame f, SetupStep step, List<Plan> active)
    {
        // A fresh tuple checks the entire pattern intersection, including
        // overlaps the client doesn't happen to exercise.
        var types = World.ReadCall(step.Target.M, step.Target.H).Signature.ParameterTypes;
        var arguments = types.Select(t => (Name: $"setupArg{_results++}", Slot: CallSlot(t))).ToArray();
        var probe = arguments.Select(a =>
        {
            var value = _s.Fresh(a.Name, 32);
            if (a.Slot.Type == "Boolean") _s.Defs.Append($"(assert (bvule {a.Name} (_ bv1 32)))\n");
            return value;
        }).ToArray();
        var matches = ArgumentsMatch(st, f, probe, step.Arguments, Cond.True);
        foreach (var previous in active)
        {
            Oblige(st, _s.Compare("=", Counter(st, previous.Cursor), Smt.Const(1, 32)),
                "declare all setups before the first call to " + Short(step.Target.Key), f.Method, st.Pc);
            var other = ArgumentsMatch(st, f, probe, previous.Steps[0].Arguments, Cond.True);
            Oblige(st, _s.Not(_s.And(matches, other)),
                $"overlapping setups for {Short(step.Target.Key)} with IL_{previous.Pc:x4}", f.Method, st.Pc,
                setupArguments: arguments);
        }
    }

    void Respond(Callee call, State st, Frame f, int end, Action<State> add, Action<State, string>? taskFault)
    {
        var target = call.CallTarget!;
        if (f.ChecksAt(st.Pc) != BodyChecks.None)
            throw new Unsupported("use setups in an ordinary sequential proof");
        if (!_plans.TryGetValue(target, out var variants) || ActivePlans(variants, st.Mem) is not { Count: > 0 } plans)
            throw new Unsupported("configure " + target.Key + " before its first call");
        var args = new Val[call.Sig.ParameterTypes.Length];
        for (int i = args.Length - 1; i >= 0; i--)
            args[i] = CallArgument(TakeAsync(st), call.Sig.ParameterTypes[i], patterns: false);
        // A setup replaces the body and its guarantees. The caller still
        // owes the target's entry contract on the actual arguments, even
        // for wildcard matches and configured exceptions.
        if (Contracts(target).BlockEnd > 0)
        {
            string site = Where(f.Method, st.Pc);
            var pass = new Pass { Where = site, CallSite = site, CallSiteMethod = f.Method, CallSitePc = st.Pc };
            var before = RunCallContract(target, args, call.MethodArgs, st.Path, st.Mem, pass);
            if (before.Count == 0) return;
            st.Path = before.Aggregate(Cond.False, (path, ret) => _s.Or(path, ret.Path));
            st.Mem = before.Skip(1).Aggregate(before[0].Mem, (mem, ret) => MergeMem(ret.Path, ret.Mem, mem));
        }
        foreach (var (step, next) in SelectResponses(plans, target, args, st, f))
        {
            if (step.Async != (taskFault != null)) throw new Unsupported("await configured tasks directly");
            if (step.Exception is { } exception)
            {
                // Both outcomes consume the attempt. Only the nonthrowing path
                // must admit a result and evaluate the configured return.
                var failed = next;
                if (step.ThrowIf is { } condition)
                {
                    var fault = PredicateResult(EvaluateSetupCallback(condition, args, next, f, st.Pc, "ThrowsWhen"));
                    failed = next.Fork(st.Pc, _s.And(next.Path, fault));
                    next.Path = _s.And(next.Path, _s.Not(fault));
                }
                if (failed.Path.K != false)
                {
                    if (taskFault != null) taskFault(failed, exception);
                    else ExceptionCheck(failed, Cond.False, exception, "throws " + exception, f, st.Pc);
                }
                if (step.ThrowIf == null || next.Path.K == false) continue;
            }
            if (step.Factory is { } factory)
            {
                // Preserve branch-specific values and the already advanced
                // cursor. The callback receives the values that passed the match.
                foreach (var result in EvaluateSetupCallback(factory, args, next, f, st.Pc, "Returns"))
                {
                    var resumed = next.Fork(end, result.Path);
                    resumed.Stack.Add(StoreTo(result.RequireValue(), CallSlot(step.Result)));
                    add(resumed);
                }
                continue;
            }
            next.Stack.Add(step.Value ?? ChooseResult(step, next, f, st.Pc));
            next.Pc = end;
            add(next);
        }
    }

    IEnumerable<(SetupStep, State)> SelectResponses(List<Plan> plans, MethodRef target, Val[] args, State st, Frame f)
    {
        var allowed = Cond.False;
        var ambiguous = Cond.False;
        List<(SetupStep Step, State Next)>? alternatives = plans.Count > 1 ? [] : null;
        foreach (var plan in plans)
        {
            var cursor = Counter(st, plan.Cursor);
            for (int i = 0; i < plan.Steps.Length; i++)
            {
                var step = plan.Steps[i];
                if (step.Target != target) continue;
                var active = plan.Ordered ? _s.Compare("=", cursor, Smt.Const((ulong)i + 1, 32)) : _s.NonZero(cursor);
                if (active.K == false) continue;
                var next = st.Fork(st.Pc, _s.And(st.Path, active));
                var matches = ArgumentsMatch(next, f, args, step.Arguments, active);
                if (plans.Count == 1)
                {
                    allowed = _s.Or(allowed, active);
                    Oblige(next, matches, $"wrong setup arguments at position {i + 1} ({Short(target.Key)})", f.Method, st.Pc);
                }
                else
                {
                    // A captured value in a matcher may have changed since setup.
                    var selected = _s.And(active, matches);
                    ambiguous = _s.Or(ambiguous, _s.And(allowed, selected));
                    allowed = _s.Or(allowed, selected);
                }
                next.Path = _s.And(next.Path, matches);
                if (!plan.Ordered) _checkPaths[plan.Pc] = _s.Or(_checkPaths[plan.Pc], next.Path);
                if (next.Path.K == false) continue;
                next.Mem = StoreMem(next.Mem, plan.Cursor, Smt.Const(0, 64), Smt.Const((ulong)i + 2, 32), 4);
                if (alternatives == null) yield return (step, next);
                else alternatives.Add((step, next));
            }
        }
        if (alternatives == null)
        {
            Oblige(st, allowed, "unexpected call to " + Short(target.Key), f.Method, st.Pc);
            yield break;
        }
        Oblige(st, allowed, "no matching setup for " + Short(target.Key), f.Method, st.Pc);
        var unique = _s.Not(ambiguous);
        Oblige(st, unique, "overlapping setups for " + Short(target.Key), f.Method, st.Pc);
        foreach (var (step, next) in alternatives)
        {
            next.Path = _s.And(next.Path, unique);
            if (next.Path.K != false) yield return (step, next);
        }
    }

    Val ChooseResult(SetupStep step, State st, Frame f, int pc)
    {
        Cond Accept(Val value, Cond range) => EvaluateSetupPredicate(step.Predicate!, value, range, st, f, pc);
        var zero = Smt.Const(0, 32);
        var possible = step.Result == "Boolean"
            ? _s.Or(Accept(zero, Cond.True), Accept(Smt.Const(1, 32), Cond.True))
            : Quantify(zero, zero, st, f, exists: true, shortCircuit: false, Accept, allWords: true);
        // Check existence before restricting the path. Otherwise an impossible
        // response for just one input silently removes that input from the proof.
        Oblige(st, possible, "no possible return for " + Short(step.Target.Key), f.Method, pc);
        var result = FreshResult(step.Result)!;
        st.Path = _s.And(st.Path, Accept(result, Cond.True));
        return result;
    }

    void CheckSetupCompletion(List<Return> returns)
    {
        foreach (var variants in _plans.Values.Distinct())
        {
            var first = variants[0];
            int sites = variants.DistinctBy(p => p.Pc).Count();
            foreach (var ret in returns)
            {
                // Every declaration must be present. One matching alternative
                // suffices per normal path, but each must be feasible somewhere.
                var active = ActivePlans(variants, ret.Mem);
                var present = Cond.True;
                var used = Cond.False;
                foreach (var plan in active)
                {
                    var cursor = LoadMem(ret.Mem, new(plan.Cursor, Smt.Const(0, 64)), 4);
                    present = _s.And(present, _s.NonZero(cursor));
                    used = _s.Or(used, _s.Compare("=", cursor, Smt.Const((ulong)plan.Steps.Length + 1, 32)));
                }
                var complete = active.Count == sites ? _s.And(present, used) : Cond.False;
                _obligations.Add(new(ret.Path, complete, first.Ordered ? "incomplete Prove.SetupSequence" : "unused Prove.Setup",
                    Where(first.Owner, first.Pc), first.Owner, first.Pc));
            }
        }
    }
}
