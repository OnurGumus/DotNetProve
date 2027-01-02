using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    const string ModelReadMarker = "Prove::ModelRead(String,Int32)Int32";
    const string ModelWriteMarker = "Prove::ModelWrite(String,Int32,Int32)Void";
    const string ExactlyOnceMarker = "Prove::CalledExactlyOnce(String)Void";
    const string ExactlyMarker = "Prove::CalledExactly(String,Int32)Void";
    const string NeverMarker = "Prove::NeverCalled(String)Void";
    const string BeforeMarker = "Prove::CalledBefore(String,String)Void";
    const string SequenceMarker = "Prove::CalledInSequence(String[])Void";

    static bool CallCheck(string key) => key is ExactlyOnceMarker or ExactlyMarker or NeverMarker or BeforeMarker or SequenceMarker
        || ArgumentMarker(key) || SequenceStep(key) || SetupMarker(key);
    static bool Stateful(MethodRef method) => method.M.HasAttribute(method.H, "StatefulModelAttribute");

    readonly HashSet<MethodRef> _transitions = [];
    readonly Dictionary<string, int> _stores = new(StringComparer.Ordinal);
    readonly Dictionary<MethodRef, int> _observedCalls = [];
    readonly Dictionary<string, (int Region, MethodRef Target)> _callNames = new(StringComparer.Ordinal);
    readonly Dictionary<int, Cond> _checkPaths = [];
    sealed record CallSequence(string[] Names, int Cursor, Dictionary<int, List<int>> Positions, List<int> StepPcs);
    readonly Dictionary<int, CallSequence> _sequences = [];
    readonly HashSet<int> _modelRegions = [];
    int _clockRegion = -1;
    bool _tracksEffects;
    bool _inEffectClause;

    // The transition is executed at each call. A body that could assume away
    // a path, mutate the program or invoke a second service is not a model.
    void ValidateTransition(Callee callee)
    {
        var method = callee.RequireDefinition();
        if (_transitions.Contains(method)) return;
        if (callee.HasThis || callee.TrustedInstance || callee.Sig.GenericParameterCount != 0 ||
            callee.Sig.ReturnType is not ("Int32" or "Boolean" or "Void") ||
            callee.Sig.ParameterTypes.Any(t => t is not ("Int32" or "Boolean")))
            throw new Unsupported("[StatefulModel] needs a static integer or Boolean model, optionally returning void");
        var m = method.M;
        if (OpaqueHelper(method) || m.HasAttribute(method.H, "DeterministicAttribute"))
            throw new Unsupported("[StatefulModel] cannot promise determinism");
        if (m.HasOwnership(method.H))
            throw new Unsupported("[StatefulModel] check ownership separately");
        int rva = m.R.GetMethodDefinition(method.H).RelativeVirtualAddress;
        if (rva == 0) throw new Unsupported("[StatefulModel] needs a body");
        var body = m.Pe.GetMethodBody(rva);
        var code = Instructions(new Frame { Method = method, Il = body.GetILReader() }, false, forwardSwitches: true);
        if (code == null || body.ExceptionRegions.Length != 0)
            throw new Unsupported("[StatefulModel] needs a finite sequential body");
        for (int index = 0; index < code.Count; index++)
        {
            var i = code[index];
            if (i.Target >= 0 && i.Target <= i.Pc)
                throw new Unsupported("[StatefulModel] loops are unsupported");
            // Only an explicit, immediately thrown framework exception models
            // a failed await. Arithmetic and precondition failures stay errors.
            if (i.Code == ILOpCode.Newobj && index + 1 < code.Count && code[index + 1].Code == ILOpCode.Throw)
            {
                if (!world.TaskWitness(method))
                    throw new Unsupported("[StatefulModel] modeled failures require a task target");
                var ctor = world.Resolve(m, MetadataTokens.EntityHandle(i.Operand));
                RequireFrameworkMember(ctor);
                if (!ctor.Key.EndsWith("::.ctor()Void", StringComparison.Ordinal) ||
                    !SupportedException(ctor.Key.Split("::")[0]))
                    throw new Unsupported("[StatefulModel] use a supported parameterless exception constructor");
                index++;
                continue;
            }
            if (i.Code == ILOpCode.Call)
            {
                var key = World.ReadCall(m, MetadataTokens.EntityHandle(i.Operand)).Key;
                if (key is ModelReadMarker or ModelWriteMarker or "System.Diagnostics.Contracts.Contract::Requires(Boolean)Void")
                    continue;
                throw new Unsupported("[StatefulModel] only ModelRead, ModelWrite and Contract.Requires are supported: " + key);
            }
            if (i.Code is ILOpCode.Nop or ILOpCode.Ret or ILOpCode.Dup or ILOpCode.Pop or ILOpCode.Ldstr
                or >= ILOpCode.Ldarg_0 and <= ILOpCode.Ldarg_s or ILOpCode.Ldarg
                or ILOpCode.Ldloc_s or ILOpCode.Ldloc or ILOpCode.Stloc_s or ILOpCode.Stloc
                or >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4
                or >= ILOpCode.Br_s and <= ILOpCode.Switch
                or >= ILOpCode.Add and <= ILOpCode.Mul or >= ILOpCode.And and <= ILOpCode.Not
                or >= ILOpCode.Ceq and <= ILOpCode.Clt_un)
                continue;
            throw new Unsupported("[StatefulModel] unsupported transition instruction " + i.Code);
        }
        // Diagnose invalid bodies and other markers before ProveFails so
        // negative fixtures can still assert the specific rejection.
        foreach (var marker in new[] { "Prove", "StateMachine", "Reachable", "Aggregate", "Invariant", "DecisionTable",
            "ConcurrentProve", "EquivalentTo", "Throws", "MustThrow", "NoThrow", "NoAlloc", "NoOverflow",
            "NoEscape", "Pure", "ProveFails" })
            if (m.HasAttribute(method.H, marker + "Attribute"))
                throw new Unsupported($"[StatefulModel] cannot also carry [{marker}]");
        _transitions.Add(method);
    }

    // Regions are ordinary symbolic memory, never pointers visible to the IL.
    // Fork, method return and conditional joins therefore preserve the state
    // and chronology of each path, including the zero on an unwritten branch.
    int ModelRegion(string name, ulong bytes)
    {
        int region = _regions.Count;
        _regions.Add(new(name, Smt.Const(bytes, 64), Logical: true));
        _modelRegions.Add(region);
        return region;
    }

    void PrepareCallChecks(MethodRef self)
    {
        _tracksEffects = world.SelectedWitnesses.Any(Stateful);
        var m = self.M;
        var md = m.R.GetMethodDefinition(self.H);
        var il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
        if (!Calls(m, il).Any(site => site.Target is { } call && CallCheck(call.Key))) return;
        PrepareCallChecks(m, Instructions(new Frame { Method = self, Il = il }, false, scanOnly: true)!);
    }

    void PrepareCallChecks(Module m, List<Instruction> code)
    {
        // The public clause scan may have queried helpers before we knew
        // which calls to count. Their summaries now need another look.
        _scopedHelpers.Clear();
        List<ContractInstruction>? operands = null;
        for (int i = 0; i < code.Count; i++)
        {
            if (code[i].Code != ILOpCode.Call) continue;
            var call = World.ReadCall(m, MetadataTokens.EntityHandle(code[i].Operand));
            string key = call.Key;
            // The synchronous scan decodes calls here, whereas a task body
            // already carries resolved names for its async interpreter.
            code[i] = code[i] with { Call = key };
            // The enclosing sequence assigns each Prove.Call its ordinal.
            if (!CallCheck(key) || SequenceStep(key)) continue;
            _checkPaths.Add(code[i].Pc, Cond.False);
            string Name(int index)
            {
                if (index < 0 || code[index].Code != ILOpCode.Ldstr)
                    throw new Unsupported("call checks need literal Type::Method names and a constant count");
                return m.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(code[index].Operand)));
            }
            if (SetupMarker(key)) continue;
            if (ArgumentMarker(key))
            {
                operands ??= ArgumentOperands(m, code);
                int index = ArgumentStart(code, operands, i, call);
                PrepareArguments(call, code[i].Pc, Name(index));
                continue;
            }
            if (key == SequenceMarker)
            {
                _sequences.Add(code[i].Pc, ReadSequence(m, code, i, Name, ref operands));
                continue;
            }
            if (key == ExactlyMarker && (i < 1 || IntLiteral(code[i - 1]) is not >= 0))
                throw new Unsupported("Prove.CalledExactly needs a nonnegative constant count");
            Observe(Name(i - (key is BeforeMarker or ExactlyMarker ? 2 : 1)));
            if (key == BeforeMarker) Observe(Name(i - 1));
        }
        PrepareSetups(m, code, operands);
    }

    CallSequence ReadSequence(Module m, List<Instruction> code, int call, Func<int, string> name,
        ref List<ContractInstruction>? operands)
    {
        // Walk the params array backwards. A position is either a literal
        // or a Prove.Call whose arguments may themselves contain branches.
        var entries = new List<(int Start, int Step)>();
        int start = call;
        while (start >= 4 && code[start - 1].Code is ILOpCode.Stelem_ref or ILOpCode.Stelem)
        {
            int value = start - 2, step = -1;
            if (code[value].Code == ILOpCode.Call)
            {
                var marker = World.ReadCall(m, MetadataTokens.EntityHandle(code[value].Operand));
                if (SequenceStep(marker.Key))
                {
                    operands ??= ArgumentOperands(m, code);
                    step = value;
                    value = ArgumentStart(code, operands, step, marker);
                }
            }
            if (value < 2 || code[value - 2].Code != ILOpCode.Dup) break;
            start = value - 2;
            entries.Add((start, step));
        }
        int length = entries.Count;
        if (length == 0 || start < 2 || code[start - 1].Code != ILOpCode.Newarr ||
            IntLiteral(code[start - 2]) != length)
            throw new Unsupported("Prove.CalledInSequence needs a nonempty list of literal Type::Method names");
        // Two arrays can carry identical names but different argument
        // checks. Reject a control-flow edge that skips the initializer.
        if (entries.Any(e => e.Step >= 0) && OperandStart(operands!, call, 0) != code[start - 2].Pc)
            throw new Unsupported("Prove.CalledInSequence needs one initializer on every path");
        var names = new string[length];
        List<int> stepPcs = [];
        Dictionary<int, List<int>> positions = [];
        for (int j = 0; j < length; j++)
        {
            var (entry, step) = entries[length - 1 - j];
            if (IntLiteral(code[entry + 1]) != j || code[entry + 2].Code != ILOpCode.Ldstr)
                throw new Unsupported("Prove.CalledInSequence needs literal Type::Method names in order");
            names[j] = name(entry + 2);
            int region = Observe(names[j]).Region;
            if (!positions.TryGetValue(region, out var indices)) positions.Add(region, indices = []);
            if (step >= 0)
            {
                var marker = World.ReadCall(m, MetadataTokens.EntityHandle(code[step].Operand));
                int expected = ModelRegion("sequence arguments", 4);
                PrepareArguments(marker, code[step].Pc, names[j], new(j, indices.Count, expected));
                stepPcs.Add(code[step].Pc);
            }
            indices.Add(j);
        }
        return new(names, ModelRegion("call sequence", 4), positions, stepPcs);
    }

    (int Region, MethodRef Target) Observe(string name)
    {
        if (_callNames.TryGetValue(name, out var known)) return known;
        var target = name.Contains('(') ? world.ByKey(name) : world.Overloads(name) is [var only] ? only : null;
        if (target == null || target.M != _self.M || target == _self || TrustedContract(target) ||
            world.Resolve(target.M, target.H) is not { HasThis: false, Sig.GenericParameterCount: 0 })
            throw new Unsupported("call checks need a unique static target in the proof assembly: " + name);
        _tracksEffects = true;
        if (_clockRegion < 0) _clockRegion = ModelRegion("call order", 4);
        if (!_observedCalls.TryGetValue(target, out int region))
            _observedCalls.Add(target, region = ModelRegion(name, 12));
        return _callNames[name] = (region, target);
    }

    void RequireSequentialCall(Frame f)
    {
        if (_indices.Count != 0 || _quiet != 0 || _contractDepth != 0 || _machine != null || _concurrent != null ||
            _inEffectClause || f.PredicateDepth != 0)
            throw new Unsupported("stateful models and call checks need a sequential method body outside contract clauses");
    }

    Val Counter(State st, int region, ulong offset = 0) => LoadMem(st.Mem, new(region, Smt.Const(offset, 64)), 4);

    bool Observed(Callee call) => call.CallTarget is { } target && _observedCalls.ContainsKey(target);

    void RecordCall(State st, Frame f, Callee call)
    {
        if (_observedCalls.Count == 0 || call.CallTarget is not { } target || !_observedCalls.TryGetValue(target, out int region))
            return;
        RequireSequentialCall(f);
        var count = Counter(st, region);
        if (_argumentLogs.TryGetValue(region, out var log)) RecordArguments(st, log, count);
        var first = Counter(st, region, 4);
        var one = Smt.Const(1, 32);
        var now = _s.Binary("bvadd", Counter(st, _clockRegion), one);
        st.Mem = StoreMem(st.Mem, _clockRegion, Smt.Const(0, 64), now, 4);
        st.Mem = StoreMem(st.Mem, region, Smt.Const(0, 64), _s.Binary("bvadd", count, one), 4);
        st.Mem = StoreMem(st.Mem, region, Smt.Const(4, 64), _s.Ite(_s.NonZero(count), first, now), 4);
        st.Mem = StoreMem(st.Mem, region, Smt.Const(8, 64), now, 4);

        // Each check observes only its own targets, from method entry.
        // Once out of order or past the end, no later call can repair it.
        foreach (var sequence in _sequences.Values)
        {
            if (!sequence.Positions.TryGetValue(region, out var positions)) continue;
            var cursor = Counter(st, sequence.Cursor);
            var matches = Cond.False;
            foreach (int position in positions)
                matches = _s.Or(matches, _s.Compare("=", cursor, Smt.Const((ulong)position, 32)));
            var next = _s.Ite(matches, _s.Binary("bvadd", cursor, one), Smt.Const(uint.MaxValue, 32));
            st.Mem = StoreMem(st.Mem, sequence.Cursor, Smt.Const(0, 64), next, 4);
        }
    }

    void ModelMarker(string key, State st, Frame f, int pc)
    {
        Val Pop() { var v = st.Stack[^1]; st.Stack.RemoveAt(st.Stack.Count - 1); return v; }
        string Name() => LiteralText(Pop()) is { Length: > 0 } name ? name :
            throw new Unsupported("a model or call check needs a nonempty literal name");
        if (key is ModelReadMarker or ModelWriteMarker)
        {
            if (!Stateful(f.Method) || (f.Method != _self && f.Pass?.ModelTransition != true))
                throw new Unsupported("ModelRead and ModelWrite require a [StatefulModel] body");
            if (pc < Contracts(f.Method).BlockEnd)
                throw new Unsupported("[StatefulModel] put state accesses after the preconditions");
            var value = key == ModelWriteMarker ? Pop() : null;
            var offset = ScaledBytes(Pop(), 4);
            string store = Name();
            if (!_stores.TryGetValue(store, out int region))
                _stores.Add(store, region = ModelRegion(store, 1UL << 34));
            if (value == null) st.Stack.Add(LoadMem(st.Mem, new(region, offset), 4));
            else st.Mem = StoreMem(st.Mem, region, offset, value, 4);
            return;
        }
        if (!f.Root) throw new Unsupported("place call checks directly in the proof being checked");
        RequireSequentialCall(f);
        if (SequenceStep(key))
        {
            if (!_argumentChecks.ContainsKey(pc))
                throw new Unsupported("put Prove.Call directly inside Prove.CalledInSequence");
            CheckArguments(key, st, f, pc);
            return;
        }
        if (!_checkPaths.TryGetValue(pc, out var previous)) throw new Unsupported("unrecognized call check");
        _checkPaths[pc] = _s.Or(previous, st.Path);
        if (ArgumentMarker(key))
        {
            CheckArguments(key, st, f, pc);
            return;
        }
        if (key == SequenceMarker)
        {
            var sequence = _sequences[pc];
            var targets = Pop();
            // A branch could have supplied a different array than the
            // initializer immediately preceding the call in the IL.
            if (targets.Strings is not { Region: >= 0, Length.K: { } length } array ||
                Smt.NullOf(targets).K != false || length != (ulong)sequence.Names.Length ||
                !_literalSlots.TryGetValue(st.Mem[array.Region], out var slots) ||
                !sequence.Names.SequenceEqual(slots.OrderBy(p => p.Key).Select(p => p.Value)))
                throw new Unsupported("Prove.CalledInSequence needs the same literal targets on every path");
            foreach (int stepPc in sequence.StepPcs) CheckSequenceStep(st, f, stepPc);
            Oblige(st, _s.Compare("=", Counter(st, sequence.Cursor), Smt.Const(length, 32)),
                $"breaks Prove.CalledInSequence({string.Join(", ", sequence.Names)})", f.Method, pc);
            return;
        }
        int Region(string name) => _callNames.TryGetValue(name, out var observed) ? observed.Region :
            throw new Unsupported("unknown call target: " + name);
        if (key == BeforeMarker)
        {
            string second = Name(), first = Name();
            var lastFirst = Counter(st, Region(first), 8);
            var firstSecond = Counter(st, Region(second), 4);
            Oblige(st, _s.And(_s.NonZero(lastFirst), _s.Compare("bvult", lastFirst, firstSecond)),
                $"breaks Prove.CalledBefore({first}, {second})", f.Method, pc);
            return;
        }
        var expected = key == ExactlyMarker ? Pop() : Smt.Const(key == NeverMarker ? 0UL : 1UL, 32);
        string target = Name();
        Oblige(st, _s.Compare("=", Counter(st, Region(target)), expected),
            $"breaks {Short(key).Replace("::", ".")}({target}, expected {expected.K})", f.Method, pc);
    }
}
