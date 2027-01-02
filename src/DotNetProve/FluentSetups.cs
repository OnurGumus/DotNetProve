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
        Val? Value = null, DelegateV? Predicate = null, string? Exception = null);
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
        for (int i = 0; i < code.Count; i++)
        {
            if (code[i].Call is not { } key) continue;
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

    // SetupPredicate validates these proof-only constraints. Run them outside
    // the application's handlers, then restore the handler before Respond
    // dispatches any configured exception.
    Cond EvaluateSetupPredicate(DelegateV predicate, Val value, Cond range, State st, Frame f, int pc)
    {
        var previous = _catchSite;
        _catchSite = null;
        try { return Predicate(predicate, value, range, st, f, pc); }
        finally { _catchSite = previous; }
    }

    // Only total scalar expressions are safe to interpret as constraints.
    // In particular a predicate must never restrict its domain with Assume.
    DelegateV SetupPredicate(Val value)
    {
        var d = value.Del ?? throw new Unsupported("use a direct predicate in Matching or Returns");
        var method = d.Fn;
        var md = method.M.R.GetMethodDefinition(method.H);
        if (md.RelativeVirtualAddress == 0) throw new Unsupported("missing setup predicate body");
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
            throw new Unsupported("use a pure scalar comparison in Matching or Returns");
        return d;
    }

    bool SetupException(Module m, EntityHandle token, string type)
    {
        // The decoded name alone cannot distinguish a local namesake from
        // the runtime exception whose inheritance determines catch dispatch.
        if (!SupportedException(type) || token.Kind != HandleKind.MethodSpecification) return false;
        var spec = m.R.GetMethodSpecification((MethodSpecificationHandle)token);
        var signature = m.R.GetBlobReader(spec.Signature);
        if (signature.ReadSignatureHeader().Kind != SignatureKind.MethodSpecification ||
            signature.ReadCompressedInteger() != 1 || signature.ReadByte() != (byte)SignatureTypeKind.Class)
            return false;
        var handle = signature.ReadTypeHandle();
        return signature.RemainingBytes == 0 && (FrameworkType(m, handle, type) || ZeroCancellationType(m, handle, type));
    }

    bool FluentMarker(Callee call, EntityHandle token, State st, Frame f)
    {
        string key = call.Key;
        if (!key.StartsWith("Prove::", StringComparison.Ordinal)) return false;
        int pc = st.Pc;
        bool step = f.Root && SequenceStep(key) && _setupCalls.ContainsKey(pc);
        if (!step && !SetupMarker(key) && !Matcher(key) && Short(key) is not ("Prove::Returns" or "Prove::Throws"))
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
            else pattern = new(type, Predicate: Short(key) == "Prove::Matching" ? SetupPredicate(TakeAsync(st)) : null);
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
            if (literal.Response is not { Value: null, Predicate: null, Exception: null } response ||
                call.MethodArgs is not [var type])
                throw new Unsupported("attach one response to Prove.Call");
            if (throws)
            {
                if (!SetupException(f.Method.M, token, type)) throw new Unsupported("unsupported setup exception " + type);
                response = response with { Exception = type };
            }
            else if (type != response.Result) throw new Unsupported("wrong setup result type for " + response.Target.Key);
            else if (value!.Del != null) response = response with { Predicate = SetupPredicate(value) };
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
        if (steps.Any(s => s.Value == null && s.Predicate == null && s.Exception == null))
            throw new Unsupported("each setup needs Returns or Throws");
        // RunTaskBody visits a site once per incoming path. Each visit
        // captures its own arguments and responses in a fresh cursor region.
        var targets = steps.Select(s => s.Target).ToArray();
        if (!_plans.TryGetValue(targets[0], out var variants))
        {
            variants = [];
            foreach (var target in targets.Distinct())
                if (!_plans.TryAdd(target, variants)) throw new Unsupported("use one straight-line setup per target");
        }
        else if (variants[0].Owner != f.Method || variants[0].Pc != st.Pc ||
            !variants[0].Steps.Select(s => s.Target).SequenceEqual(targets) || ActivePlan(variants, st.Mem) != null)
            throw new Unsupported("use one straight-line setup per target");
        var plan = new Plan(steps, ordered, ModelRegion("setup cursor", 4), f.Method, st.Pc);
        variants.Add(plan);
        st.Mem = StoreMem(st.Mem, plan.Cursor, Smt.Const(0, 64), Smt.Const(1, 32), 4);
        _checkPaths[st.Pc] = _s.Or(_checkPaths[st.Pc], st.Path);
        string marker = ordered ? "Prove.SetupSequence" : "Prove.Setup";
        RuntimeContract(f, st, st.Pc, "callSetup", marker,
            marker + " supplies responses for " + string.Join(", ", steps.Select(s => Short(s.Target.Key))));
    }

    static Plan? ActivePlan(List<Plan> variants, ImmutableDictionary<int, string> memory)
    {
        Plan? active = null;
        foreach (var plan in variants)
        {
            if (!memory.ContainsKey(plan.Cursor)) continue;
            if (active != null) throw new Unsupported("different setup responses meet");
            active = plan;
        }
        return active;
    }

    void Respond(Callee call, State st, Frame f, int end, Action<State> add, Action<State, string>? taskFault)
    {
        var target = call.CallTarget!;
        if (f.ChecksAt(st.Pc) != BodyChecks.None)
            throw new Unsupported("use setups in an ordinary sequential proof");
        if (!_plans.TryGetValue(target, out var variants) || ActivePlan(variants, st.Mem) is not { } plan)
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
        var cursor = Counter(st, plan.Cursor);
        var allowed = Cond.False;
        for (int i = 0; i < plan.Steps.Length; i++)
        {
            var step = plan.Steps[i];
            if (step.Target != target) continue;
            if (step.Async != (taskFault != null)) throw new Unsupported("await configured tasks directly");
            var active = plan.Ordered ? _s.Compare("=", cursor, Smt.Const((ulong)i + 1, 32)) : _s.NonZero(cursor);
            if (active.K == false) continue;
            allowed = _s.Or(allowed, active);
            var next = st.Fork(st.Pc, _s.And(st.Path, active));
            var matches = ArgumentsMatch(next, f, args, step.Arguments, active);
            Oblige(next, matches, $"wrong setup arguments at position {i + 1} ({Short(target.Key)})", f.Method, st.Pc);
            next.Path = _s.And(next.Path, matches);
            if (next.Path.K == false) continue;
            next.Mem = StoreMem(next.Mem, plan.Cursor, Smt.Const(0, 64), Smt.Const((ulong)i + 2, 32), 4);
            if (step.Exception is { } exception)
            {
                if (taskFault != null) taskFault(next, exception);
                else ExceptionCheck(next, Cond.False, exception, "throws " + exception, f, st.Pc);
                continue;
            }
            next.Stack.Add(step.Value ?? ChooseResult(step, next, f, st.Pc));
            next.Pc = end;
            add(next);
        }
        Oblige(st, allowed, "unexpected call to " + Short(target.Key), f.Method, st.Pc);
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
            foreach (var ret in returns)
            {
                // An unvisited setup still owes completion with a zero cursor.
                var plan = ActivePlan(variants, ret.Mem) ?? variants[0];
                var cursor = LoadMem(ret.Mem, new(plan.Cursor, Smt.Const(0, 64)), 4);
                var complete = _s.Compare("=", cursor, Smt.Const((ulong)plan.Steps.Length + 1, 32));
                _obligations.Add(new(ret.Path, complete, plan.Ordered ? "incomplete Prove.SetupSequence" : "unused Prove.Setup",
                    Where(plan.Owner, plan.Pc), plan.Owner, plan.Pc));
            }
    }
}
