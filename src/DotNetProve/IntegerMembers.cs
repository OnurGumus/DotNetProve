sealed partial class Proof
{
    Val CheckedInteger(Val v, bool fromSigned, bool toSigned, int bits, int stackWidth, State st, Frame f, int pc)
    {
        // The target's bits: v cut down, or v extended as the source reads it.
        Val target = bits < v.Width ? _s.Resize(v, bits, false) : _s.Resize(v, bits, fromSigned);
        int wide = OverflowMath.ComparisonBits(v.Width, bits);
        Val asIs = _s.Resize(v, wide, fromSigned);
        Val asTarget = _s.Resize(target, wide, toSigned);
        NumericGuard(st, _s.Compare("=", asIs, asTarget), "overflows (checked conversion)", f, pc, "System.OverflowException");
        Val converted = _s.Resize(target, stackWidth, toSigned);
        return f.NoOverflow ? converted with { View = OverflowMath.StackView(bits, stackWidth, toSigned) } : converted;
    }

    bool IntegerMember(Callee call, State st, Frame f, int pc)
    {
        if (call.HasThis || UsesZeroCore()) return false;
        if (call.Key is "System.Numerics.BitOperations::LeadingZeroCount(UInt32)Int32"
            or "System.Numerics.BitOperations::TrailingZeroCount(UInt32)Int32"
            or "System.Numerics.BitOperations::Log2(UInt32)Int32")
        {
            RequireFrameworkMember(call);
            Val word = PopNumber(st);
            string op = MethodName(call.Key);
            // The last set bit visited wins. Log2(0) is 0, both counts at 0 are 32.
            Val result = Smt.Const(op == "Log2" ? 0UL : 32UL, 32);
            for (int i = 0; i < 32; i++)
            {
                int bit = op == "TrailingZeroCount" ? 31 - i : i;
                var set = _s.NonZero(_s.Binary("bvand", word, Smt.Const(1UL << bit, 32)));
                result = _s.Ite(set, Smt.Const((ulong)(op == "LeadingZeroCount" ? 31 - bit : bit), 32), result);
            }
            st.Stack.Add(result);
            return true;
        }
        string target = call.Sig.ReturnType;
        if (call.Key.StartsWith("System.Convert::", StringComparison.Ordinal) &&
            call.Sig.ParameterTypes is [var source] && PrimitiveRules.DecimalInteger(source, true)
            && PrimitiveRules.DecimalInteger(target, true) && call.Key == $"System.Convert::To{target}({source}){target}")
        {
            RequireFrameworkMember(call);
            int bits = 8 * PrimitiveRules.FixedBytes(target);
            st.Stack.Add(CheckedInteger(PopNumber(st), PrimitiveRules.Signed(source), PrimitiveRules.Signed(target),
                bits, Math.Max(32, bits), st, f, pc));
            return true;
        }
        if (call.Key == "System.BitConverter::ToInt32(Byte[],Int32)Int32")
        {
            RequireFrameworkMember(call);
            Val start = PopNumber(st), array = PopNumber(st);
            NumericGuard(st, _s.Not(Smt.NullOf(array)), "reads a null byte array", f, pc, "System.ArgumentNullException");
            if (st.Path.K == false) return true;
            var span = array.Span ?? throw new Unsupported("BitConverter without byte storage");
            NumericGuard(st, _s.Compare("bvult", start, span.Length), "start index out of range", f, pc, "System.ArgumentOutOfRangeException");
            Val remaining = _s.Binary("bvsub", span.Length, start);
            NumericGuard(st, _s.Compare("bvuge", remaining, Smt.Const(4, 32)), "reads four bytes out of range", f, pc, "System.ArgumentException");
            UseSpan(st, span, f.Method, pc);
            var offset = _s.Binary("bvadd", span.Start, _s.Resize(start, 64, false));
            st.Stack.Add(LoadMem(st.Mem, new(span.Mem, offset), 4));
            return true;
        }
        return false;
    }
}
