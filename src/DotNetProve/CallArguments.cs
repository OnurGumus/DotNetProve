using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    static bool SequenceStep(string key) => key.StartsWith("Prove::Call(", StringComparison.Ordinal);

    static bool ArgumentMarker(string key) =>
        key.StartsWith("Prove::CalledWith(", StringComparison.Ordinal) ||
        key.StartsWith("Prove::AlwaysCalledWith(", StringComparison.Ordinal) ||
        key.StartsWith("Prove::NeverCalledWith(", StringComparison.Ordinal);

    // Identify the target before executing the proof, even when a later
    // argument is an expression with its own calls or conditional branches.
    static List<ContractInstruction> ArgumentOperands(Module m, List<Instruction> code)
    {
        var operands = new List<ContractInstruction>(code.Count);
        foreach (var x in code)
        {
            if (x.Code.IsBranch() && x.Target < 0)
                throw new Unsupported("invalid branch while checking call arguments");
            var (pops, pushes) = StackEffect(x.Code);
            if (InstructionEffects.CallSite((int)x.Code))
            {
                var shape = CallShape(m, MetadataTokens.EntityHandle(x.Operand));
                pops = IlRules.CallPops(shape.Count, shape.HasThis, (int)x.Code);
                pushes = IlRules.CallPushes(!shape.Returns, (int)x.Code);
            }
            operands.Add(new(x.Pc, x.End, pops, pushes, null, x.SwitchTargets ?? (x.Target >= 0 ? [x.Target] : []),
                x.Code is ILOpCode.Br or ILOpCode.Br_s));
        }
        return operands;
    }

    static int ArgumentStart(List<Instruction> code, List<ContractInstruction> operands, int i, World.CallReference call)
    {
        int start = OperandStart(operands, i, 0, call.Signature.ParameterTypes.Length);
        int index = code.FindIndex(x => x.Pc == start);
        if (index < 0 || code[index].Code != ILOpCode.Ldstr)
            throw new Unsupported("argument checks need a literal Type::Method followed by the expected arguments");
        return index;
    }

    sealed class ArgumentLog(string[] types)
    {
        public readonly string[] Types = types;
        public readonly List<(int Presence, Val Ordinal, Val[] Values)> Calls = [];
    }

    sealed record SequencePosition(int Index, int Ordinal, int ExpectedRegion)
    {
        public readonly List<Val[]> Snapshots = [];
    }
    readonly Dictionary<int, ArgumentLog> _argumentLogs = [];
    readonly Dictionary<int, (string Target, ArgumentLog Log, SequencePosition? Step)> _argumentChecks = [];

    void PrepareArguments(World.CallReference call, int pc, string name, SequencePosition? step = null)
    {
        var types = call.MethodArgs;
        if (types.Length > 4 || types.Length == 0 && step == null || types.Any(t => t is not ("Int32" or "Boolean")) ||
            call.Signature.Header.IsInstance || call.Signature.ReturnType != (step == null ? "Void" : "String") ||
            !call.Signature.ParameterTypes.SequenceEqual(types.Select((_, i) => "!!" + i).Prepend("String")))
            throw new Unsupported("argument checks need one to four int or bool values");
        var (region, target) = Observe(name);
        if (!world.Resolve(target.M, target.H).Sig.ParameterTypes.SequenceEqual(types))
            throw new Unsupported("argument checks need the exact parameter count and types of " + target.Key);
        if (!_argumentLogs.TryGetValue(region, out var log))
            _argumentLogs.Add(region, log = new(types));
        _argumentChecks.Add(pc, (name, log, step));
    }

    Val[] ArgumentValues(State st, ArgumentLog log, bool patterns = false)
    {
        int first = st.Stack.Count - log.Types.Length;
        var values = new Val[log.Types.Length];
        for (int i = 0; i < values.Length; i++)
            values[i] = CallArgument(st.Stack[first + i], log.Types[i], patterns);
        return values;
    }

    void RecordArguments(State st, ArgumentLog log, Val ordinal)
    {
        // Values are immutable snapshots. Only this occurrence's presence
        // needs to follow memory across forks, joins, helpers and awaits.
        int presence = ModelRegion("call arguments", 1);
        log.Calls.Add((presence, ordinal, ArgumentValues(st, log)));
        st.Mem = StoreMem(st.Mem, presence, Smt.Const(0, 64), Smt.Const(1, 8), 1);
    }

    void CheckArguments(string key, State st, Frame f, int pc)
    {
        var (target, log, step) = _argumentChecks[pc];
        var expected = ArgumentValues(st, log, patterns: true);
        int start = st.Stack.Count - expected.Length - 1;
        if (LiteralText(st.Stack[start]) != target)
            throw new Unsupported("argument checks need the same literal target on every path");
        // Prove.Call returns the literal name to the enclosing params array.
        st.Stack.RemoveRange(start + 1, expected.Length);
        if (step != null)
        {
            // A later argument may throw before CalledInSequence is reached.
            // Keep values and matchers together across path joins.
            step.Snapshots.Add(expected);
            st.Mem = StoreMem(st.Mem, step.ExpectedRegion, Smt.Const(0, 64), Smt.Const((ulong)step.Snapshots.Count, 32), 4);
            return;
        }
        st.Stack.RemoveAt(start);
        var (matched, missed) = MatchArguments(st, f, log, expected, Cond.True);
        string marker = Short(key);
        var valid = marker switch
        {
            "Prove::CalledWith" => matched,
            "Prove::NeverCalledWith" => _s.Not(matched),
            "Prove::AlwaysCalledWith" => _s.And(matched, _s.Not(missed)),
            _ => throw new Unsupported("unknown argument check")
        };
        Oblige(st, valid, $"breaks {marker.Replace("::", ".")}({target})", f.Method, pc);
    }

    void CheckSequenceStep(State st, Frame f, int pc)
    {
        var (target, log, position) = _argumentChecks[pc];
        var step = position ?? throw new Unsupported("missing sequence position");
        var snapshot = Counter(st, step.ExpectedRegion);
        Cond matched = Cond.False;
        for (int i = 0; i < step.Snapshots.Count; i++)
        {
            var active = _s.Compare("=", snapshot, Smt.Const((ulong)i + 1, 32));
            if (active.K != false)
                matched = _s.Or(matched, MatchArguments(st, f, log, step.Snapshots[i], active, step).Matched);
        }
        Oblige(st, matched, $"breaks Prove.CalledInSequence at position {step.Index + 1} ({target})", f.Method, pc);
    }

    (Cond Matched, Cond Missed) MatchArguments(State st, Frame f, ArgumentLog log, Val[] expected, Cond selected, SequencePosition? step = null)
    {
        Cond matched = Cond.False, missed = Cond.False;
        foreach (var (presence, ordinal, values) in log.Calls)
        {
            if (!st.Mem.ContainsKey(presence)) continue;
            var active = _s.NonZero(LoadMem(st.Mem, new(presence, Smt.Const(0, 64)), 1));
            // Use the pre-call count on this path. The log itself also
            // contains calls on other branches and in other helper frames.
            if (step != null)
                active = _s.And(active, _s.Compare("=", ordinal, Smt.Const((ulong)step.Ordinal, 32)));
            active = _s.And(active, selected);
            var same = ArgumentsMatch(st, f, values, expected, active);
            matched = _s.Or(matched, _s.And(active, same));
            missed = _s.Or(missed, _s.And(active, _s.Not(same)));
        }
        return (matched, missed);
    }
}
