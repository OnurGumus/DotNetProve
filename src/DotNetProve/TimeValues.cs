sealed partial class Proof
{
    // Logical values only. Offset and Kind are unobservable to these operations.
    // In particular DateTimeOffset.Ticks is *not* the represented value.
    static bool TimeType(string? type) => type is "System.DateTimeOffset" or "System.DateTime" or "System.TimeSpan";

    bool FrameworkTime(string? type) => type != null && TimeType(type) && !UsesZeroCore() &&
        !world.AmbiguousStorage.Contains(type) &&
        world.Types.GetValueOrDefault(type) is { } def &&
        world.Types.GetValueOrDefault("System.Object") is { } core && core.M == def.M;

    void AssumeTicks(string bits, string? type)
    {
        if (type is "System.DateTime" or "System.DateTimeOffset" && FrameworkTime(type))
            _s.Defs.Append($"(assert (bvule {bits} (_ bv{DateTime.MaxValue.Ticks} 64)))\n");
    }

    // The UTC ticks occupy eight logical bytes. Inline storage also
    // includes the offset and padding in the framework DateTimeOffset.
    int ScalarStorageBytes(Slot slot) =>
        slot.Type == "System.DateTimeOffset" && FrameworkTime(slot.Type) ? 16 : slot.Bits / 8;

    // Enforce the domain at every typed read, including packed and by-ref
    // rows. An index can be bound by a quantifier, so keep the range in
    // the term itself. Every valid tick value remains representable.
    Val DecodeDateTicks(Val raw)
    {
        var max = Smt.Const((ulong)DateTime.MaxValue.Ticks, 64);
        return _s.Ite(_s.Compare("bvule", raw, max), raw, max);
    }

    Val CompareTicks(Val left, Val right) =>
        _s.Ite(_s.Compare("bvslt", left, right), Smt.Const(uint.MaxValue, 32),
            _s.FromCond(_s.Compare("bvsgt", left, right)));

    bool CompareTimeValues(Callee call, string[] args, State st, Frame frame, int pc)
    {
        if (args is not [var type] || call.HasThis || !FSharpMember(call)) return false;
        bool option = OpenName(type) == OptionType && type.EndsWith('>');
        if (!FrameworkTime(option ? FunctionalTypes(type)[0] : type)) return false;
        bool order = call.Key == "Microsoft.FSharp.Core.LanguagePrimitives/HashCompare::GenericComparisonIntrinsic(!!0,!!0)Int32`1";
        string? test = GenericComparison(call);
        if (!order && test == null) return false;
        var stack = st.Stack;
        Val a = stack[^2], b = stack[^1];
        stack.RemoveRange(stack.Count - 2, 2);
        // None sorts before every Some, including Some TimeSpan.MinValue.
        var cmp = option
            ? _s.Ite(Smt.NullOf(a), _s.Ite(Smt.NullOf(b), ZeroIndex, Smt.Const(uint.MaxValue, 32)),
                _s.Ite(Smt.NullOf(b), OneIndex, CompareTicks(a.Some ?? Smt.Const(0, 64), b.Some ?? Smt.Const(0, 64))))
            : CompareTicks(a, b);
        if (order) stack.Add(cmp);
        else
        {
            string edit = EditedOperator(frame, pc, "");
            var result = _s.Compare(edit == "" ? test! : TimeComparison(edit), cmp, ZeroIndex);
            stack.Add(_s.FromCond(edit == "op_Inequality" ? _s.Not(result) : result));
        }
        return true;
    }

    Val? TimeConstant(Module module, int token, string field)
    {
        int at = field.IndexOf("::", StringComparison.Ordinal);
        if (at < 0 || !FrameworkTime(field[..at])) return null;
        if (!FrameworkFieldReference(module, token, field[..at], field[(at + 2)..]))
            throw new Unsupported("unresolved time field " + field);
        return field switch
        {
            "System.TimeSpan::Zero" or "System.DateTime::MinValue" or "System.DateTimeOffset::MinValue" => Smt.Const(0, 64),
            "System.TimeSpan::MinValue" => Smt.Const(1UL << 63, 64),
            "System.TimeSpan::MaxValue" => Smt.Const(long.MaxValue, 64),
            "System.DateTime::MaxValue" or "System.DateTimeOffset::MaxValue" => Smt.Const((ulong)DateTime.MaxValue.Ticks, 64),
            _ => throw new Unsupported("time field " + field)
        };
    }

    static string TimeComparison(string op) => op switch
    {
        "op_LessThan" => "bvslt",
        "op_LessThanOrEqual" => "bvsle",
        "op_GreaterThan" => "bvsgt",
        "op_GreaterThanOrEqual" => "bvsge",
        "Equals" or "op_Equality" or "op_Inequality" => "=",
        "Compare" or "CompareTo" => "compare",
        _ => throw new Unsupported("time operation " + op)
    };

    bool TimeCall(Callee call, State st, Frame frame, int pc)
    {
        if (!call.Key.StartsWith("System.DateTime", StringComparison.Ordinal) &&
            !call.Key.StartsWith("System.TimeSpan::", StringComparison.Ordinal)) return false;
        string key = Short(call.Key);
        int at = key.IndexOf("::", StringComparison.Ordinal);
        if (at < 0 || !FrameworkTime(key[..at])) return false;
        RequireFrameworkMember(call);
        string type = key[..at], op = key[(at + 2)..];
        var stack = st.Stack;
        Val Pop() { var v = stack[^1]; stack.RemoveAt(stack.Count - 1); return v; }
        Val Receiver()
        {
            var address = Pop().Ref ?? throw new Unsupported("unknown time receiver");
            return Load(st, address, SlotOf(type), frame, pc);
        }
        if (call.HasThis && call.Sig.ParameterTypes.Length == 0 &&
            op == (type == "System.DateTimeOffset" ? "get_UtcTicks" : "get_Ticks"))
        {
            stack.Add(Receiver());
            return true;
        }
        if (!(call.HasThis ? call.Sig.ParameterTypes is [var t] && t == type
            : call.Sig.ParameterTypes is [var a, var b] && a == type && b == type))
            throw new Unsupported("time operation " + key);
        op = EditedOperator(frame, pc, op);
        string comparison = TimeComparison(op);
        Val right = Pop(), left = call.HasThis ? Receiver() : Pop();
        if (comparison == "compare")
            stack.Add(CompareTicks(left, right));
        else
        {
            var result = _s.Compare(comparison, left, right);
            stack.Add(_s.FromCond(op == "op_Inequality" ? _s.Not(result) : result));
        }
        return true;
    }
}
