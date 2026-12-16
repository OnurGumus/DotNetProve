using System.Reflection.Metadata;

sealed partial class Proof
{
    const string NullGuard = "System.ArgumentNullException::ThrowIfNull(Object,String)Void";
    const string EmptyGuard = "System.ArgumentException::ThrowIfNullOrEmpty(String,String)Void";
    const string NegativeGuard = "System.ArgumentOutOfRangeException::ThrowIfNegative(!!0,String)Void`1";
    const string ZeroGuard = "System.ArgumentOutOfRangeException::ThrowIfZero(!!0,String)Void`1";

    // Restrict generic math to built-in integers. User-defined numeric types
    // may implement IsNegative or IsZero with arbitrary code.
    static bool ArgumentGuard([System.Diagnostics.CodeAnalysis.NotNullWhen(true)] Callee? callee) => callee is { HasThis: false } && callee.Key switch
    {
        NullGuard or EmptyGuard => callee.MethodArgs.Length == 0,
        NegativeGuard or ZeroGuard => callee.MethodArgs is ["SByte" or "Byte" or "Int16" or "UInt16"
            or "Int32" or "UInt32" or "Int64" or "UInt64" or "IntPtr" or "UIntPtr"],
        _ => false
    };

    // ZeroCore supplies concrete overloads in place of generic math.
    bool ZeroArgumentGuard(Callee callee) => TypedThrows && !callee.HasThis && callee.Key is
        ("System.ArgumentOutOfRangeException::ThrowIfNegative(Int32,String)Void"
        or "System.ArgumentOutOfRangeException::ThrowIfNegative(Int64,String)Void"
        or "System.ArgumentOutOfRangeException::ThrowIfNegative(IntPtr,String)Void") && UsesZeroCore();

    // Only trusted framework implementations have the modelled effects.
    // The caller still scans every instruction after the guard.
    bool ModelledArgumentGuard(Callee callee)
    {
        if (!ArgumentGuard(callee) && !ZeroArgumentGuard(callee))
            return false;
        RequireFrameworkMember(callee);
        return true;
    }

    // Calls supplies the offset after the call. Accept only the straight-line
    // prefix "load parameter, load literal parameter name (or null), call".
    // Any branch, computation or other statement ends the implicit contract.
    static bool DirectGuard(BlobReader il, int start, int end, bool instance)
    {
        il.Offset = start;
        int op;
        do { op = il.ReadByte(); } while (op == (int)ILOpCode.Nop);
        if (op == 0xfe) op = 0xfe00 | il.ReadByte();
        int operand = (ILOpCode)op switch
        {
            ILOpCode.Ldarg_s => il.ReadByte(),
            ILOpCode.Ldarg => il.ReadUInt16(),
            _ => 0
        };
        if (IlDecoder.ArgumentLoad(op, operand) < (instance ? 1 : 0)) return false;
        switch ((ILOpCode)il.ReadByte())
        {
            case ILOpCode.Ldstr: il.Offset += 4; break;
            case ILOpCode.Ldnull: break;
            default: return false;
        }
        return il.Offset == end - 5 && il.ReadByte() == (byte)ILOpCode.Call;
    }

    Cond IsNullOrEmpty(Val s) => s.IsNullLiteral ? Cond.True
        : _s.Or(Smt.NullOf(s), _s.Compare("=", Text(s, "string.IsNullOrEmpty").Length, Smt.Const(0, 32)));

    void CheckArgumentGuard(Callee callee, Val value, string? parameter, State st, Frame f, int pc)
    {
        Cond valid;
        if (callee.Key == NullGuard)
            valid = _s.Not(Smt.NullOf(value));
        else if (callee.Key == EmptyGuard)
            valid = _s.Not(IsNullOrEmpty(value));
        else
        {
            var slot = SlotOf(callee.MethodArgs.Length == 0 ? callee.Sig.ParameterTypes[0] : callee.MethodArgs[0]);
            value = StoreTo(value, slot);
            valid = callee.Key == ZeroGuard ? _s.NonZero(value)
                : slot.Signed ? _s.Compare("bvsge", value, Smt.Const(0, value.Width)) : Cond.True;
        }

        string name = Short(callee.Key) + (parameter is null ? "" : $"({parameter})");
        // An inline callback has no contract pass. Its guard must hold for
        // each invocation reached by the predicate, including short-circuit scans.
        if (TracksExceptions(f, pc))
        {
            if (callee.Key is NullGuard or EmptyGuard)
                ExceptionCheck(st, _s.Not(Smt.NullOf(value)), "System.ArgumentNullException", name, f, pc);
            if (callee.Key != NullGuard)
                ExceptionCheck(st, valid, callee.Key == EmptyGuard ? "System.ArgumentException" : "System.ArgumentOutOfRangeException", name, f, pc);
        }
        else if (f.Pass is not null && pc < Contracts(f.Method).GuardEnd)
        {
            // In a typed summary the callee's own proof checks the guard
            // against its list. Only a successful guard can reach Ensures.
            if (f.Pass.CallSite != null && f.Method.M.HasAttribute(f.Method.H, "ThrowsAttribute"))
            {
                var fails = _s.And(st.Path, _s.Not(valid));
                if (fails.K != false) _exceptionalExits.Add(new(fails, null, st.Mem, st.Trace));
                st.Path = _s.And(st.Path, valid);
            }
            else Require(st, valid, f, name, pc);
        }
        else
            NumericGuard(st, valid, "throws in " + name, f, pc);
    }
}
