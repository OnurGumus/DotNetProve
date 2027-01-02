using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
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

    sealed class ArgumentLog(string[] types)
    {
        public readonly string[] Types = types;
        public readonly List<(int Presence, Val[] Values)> Calls = [];
    }

    readonly Dictionary<int, ArgumentLog> _argumentLogs = [];
    readonly Dictionary<int, (string Target, ArgumentLog Log)> _argumentChecks = [];

    void PrepareArguments(World.CallReference call, int pc, string name)
    {
        var types = call.MethodArgs;
        if (types.Length is < 1 or > 4 || types.Any(t => t is not ("Int32" or "Boolean")) ||
            call.Signature.Header.IsInstance || call.Signature.ReturnType != "Void" ||
            !call.Signature.ParameterTypes.SequenceEqual(types.Select((_, i) => "!!" + i).Prepend("String")))
            throw new Unsupported("argument checks need one to four int or bool values");
        var (region, target) = Observe(name);
        if (!world.Resolve(target.M, target.H).Sig.ParameterTypes.SequenceEqual(types))
            throw new Unsupported("argument checks need the exact parameter count and types of " + target.Key);
        if (!_argumentLogs.TryGetValue(region, out var log))
            _argumentLogs.Add(region, log = new(types));
        _argumentChecks.Add(pc, (name, log));
    }

    Val[] ArgumentValues(State st, ArgumentLog log)
    {
        int first = st.Stack.Count - log.Types.Length;
        var values = new Val[log.Types.Length];
        for (int i = 0; i < values.Length; i++)
            values[i] = StoreTo(st.Stack[first + i], CallSlot(log.Types[i]));
        return values;
    }

    void RecordArguments(State st, ArgumentLog log)
    {
        // Values are immutable snapshots. Only this occurrence's presence
        // needs to follow memory across forks, joins, helpers and awaits.
        int presence = ModelRegion("call arguments", 1);
        log.Calls.Add((presence, ArgumentValues(st, log)));
        st.Mem = StoreMem(st.Mem, presence, Smt.Const(0, 64), Smt.Const(1, 8), 1);
    }

    void CheckArguments(string key, State st, Frame f, int pc)
    {
        var (target, log) = _argumentChecks[pc];
        var expected = ArgumentValues(st, log);
        int start = st.Stack.Count - expected.Length - 1;
        if (LiteralText(st.Stack[start]) != target)
            throw new Unsupported("argument checks need the same literal target on every path");
        st.Stack.RemoveRange(start, expected.Length + 1);

        Cond matched = Cond.False, missed = Cond.False;
        foreach (var (presence, values) in log.Calls)
        {
            if (!st.Mem.ContainsKey(presence)) continue;
            var active = _s.NonZero(LoadMem(st.Mem, new(presence, Smt.Const(0, 64)), 1));
            Cond same = Cond.True;
            for (int i = 0; i < values.Length; i++)
                same = _s.And(same, _s.Compare("=", values[i], expected[i]));
            matched = _s.Or(matched, _s.And(active, same));
            missed = _s.Or(missed, _s.And(active, _s.Not(same)));
        }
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
}
