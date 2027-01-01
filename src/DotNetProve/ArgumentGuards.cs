using System.Reflection.Metadata;

sealed partial class Proof
{
    const string NullGuard = "System.ArgumentNullException::ThrowIfNull(Object,String)Void";
    const string EmptyGuard = "System.ArgumentException::ThrowIfNullOrEmpty(String,String)Void";
    const string WhiteGuard = "System.ArgumentException::ThrowIfNullOrWhiteSpace(String,String)Void";
    const string RangeGuard = "System.ArgumentOutOfRangeException::ThrowIf";
    const string NegativeGuard = "System.ArgumentOutOfRangeException::ThrowIfNegative(!!0,String)Void`1";
    const string ZeroGuard = "System.ArgumentOutOfRangeException::ThrowIfZero(!!0,String)Void`1";

    // Restrict generic math to built-in integers. User-defined numeric types
    // may implement IsNegative or IsZero with arbitrary code.
    static bool ArgumentGuard([System.Diagnostics.CodeAnalysis.NotNullWhen(true)] Callee? callee) => callee is { HasThis: false } && callee.Key switch
    {
        NullGuard or EmptyGuard or WhiteGuard => callee.MethodArgs.Length == 0,
        NegativeGuard or ZeroGuard or RangeGuard + "NegativeOrZero(!!0,String)Void`1"
            or RangeGuard + "LessThan(!!0,!!0,String)Void`1" or RangeGuard + "GreaterThan(!!0,!!0,String)Void`1"
            or RangeGuard + "LessThanOrEqual(!!0,!!0,String)Void`1" or RangeGuard + "GreaterThanOrEqual(!!0,!!0,String)Void`1"
            or RangeGuard + "Equal(!!0,!!0,String)Void`1" or RangeGuard + "NotEqual(!!0,!!0,String)Void`1" => callee.MethodArgs is ["SByte" or "Byte" or "Int16" or "UInt16"
            or "Int32" or "UInt32" or "Int64" or "UInt64" or "IntPtr" or "UIntPtr"],
        _ => false
    };

    // ZeroCore supplies concrete overloads in place of generic math.
    bool ZeroArgumentGuard(Callee callee) => !callee.HasThis && callee.Key is
        ("System.ArgumentOutOfRangeException::ThrowIfNegative(Int32,String)Void"
        or "System.ArgumentOutOfRangeException::ThrowIfNegative(Int64,String)Void"
        or "System.ArgumentOutOfRangeException::ThrowIfNegative(IntPtr,String)Void"
        or RangeGuard + "NegativeOrZero(Int32,String)Void"
        or RangeGuard + "NotEqual(Int32,Int32,String)Void"
        or RangeGuard + "GreaterThan(Int32,Int32,String)Void"
        or RangeGuard + "LessThan(Int32,Int32,String)Void"
        or RangeGuard + "LessThan(IntPtr,IntPtr,String)Void") && UsesZeroCore();

    // Only trusted framework implementations have the modelled effects.
    // The caller still scans every instruction after the guard.
    bool ModelledArgumentGuard(Callee callee)
    {
        if (!ArgumentGuard(callee) && !ZeroArgumentGuard(callee))
            return false;
        RequireFrameworkMember(callee);
        return true;
    }

    // Only parameter loads and integral literals can supply the bounds.
    // A conversion of a literal (e.g. ldc.i4.3; conv.i8) is still constant.
    static bool GuardOperand(ref BlobReader il, bool instance, bool literal = false)
    {
        int op = il.ReadByte();
        if (op == 0xfe) op = 0xfe00 | il.ReadByte();
        if (literal && (ILOpCode)op is >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i8)
        {
            il.Offset += OperandSize((ILOpCode)op);
            var peek = il;
            if (peek.RemainingBytes > 0 && (ILOpCode)peek.ReadByte() is
                ILOpCode.Conv_i8 or ILOpCode.Conv_u8 or ILOpCode.Conv_i or ILOpCode.Conv_u)
                il = peek;
            return true;
        }
        int operand = (ILOpCode)op switch
        {
            ILOpCode.Ldarg_s => il.ReadByte(),
            ILOpCode.Ldarg => il.ReadUInt16(),
            _ => 0
        };
        return IlOperands.ArgumentLoad(op, operand) >= (instance ? 1 : 0);
    }

    static bool DirectGuard(BlobReader il, int start, int end, bool instance, bool binary)
    {
        il.Offset = start;
        while (il.Offset < end && il.ReadByte() == (byte)ILOpCode.Nop) { }
        il.Offset--;
        if (!GuardOperand(ref il, instance) || binary && !GuardOperand(ref il, instance, true)) return false;
        switch ((ILOpCode)il.ReadByte())
        {
            case ILOpCode.Ldstr: il.Offset += 4; break;
            case ILOpCode.Ldnull: break;
            default: return false;
        }
        return il.Offset == end - 5 && il.ReadByte() == (byte)ILOpCode.Call;
    }

    // The only edge leaving the guard must land immediately after throw.
    // An arbitrary condition or exception factory cannot become a Requires.
    bool DirectThrow(BlobReader il, int start, int end, bool instance, Callee ctor, out int branch)
    {
        branch = -1;
        if (!ctor.HasThis || Short(ctor.Key) is not ("System.ArgumentOutOfRangeException::.ctor" or
            "System.ArgumentNullException::.ctor" or "System.ArgumentException::.ctor") ||
            ctor.Sig.ParameterTypes.Length > 2 || ctor.Sig.ParameterTypes.Any(t => t != "String") ||
            end >= il.Length || end - start < 8) return false;
        il.Offset = start;
        if (!GuardOperand(ref il, instance)) return false;
        var look = il;
        bool binary = GuardOperand(ref look, instance, true);
        if (binary) il = look;
        branch = il.Offset;
        var op = (ILOpCode)il.ReadByte();
        if (binary ? op is not (>= ILOpCode.Beq_s and <= ILOpCode.Blt_un_s or >= ILOpCode.Beq and <= ILOpCode.Blt_un)
                   : op is not (ILOpCode.Brtrue or ILOpCode.Brtrue_s or ILOpCode.Brfalse or ILOpCode.Brfalse_s))
            return false;
        int delta = op.GetBranchOperandSize() == 1 ? il.ReadSByte() : il.ReadInt32();
        if (il.Offset + delta != end + 1) return false;
        foreach (var _ in ctor.Sig.ParameterTypes)
        {
            if (il.Offset >= end - 5) return false;
            var arg = (ILOpCode)il.ReadByte();
            if (arg == ILOpCode.Ldstr) il.Offset += 4;
            else if (arg != ILOpCode.Ldnull) return false;
        }
        if (il.Offset != end - 5 || il.ReadByte() != (byte)ILOpCode.Newobj) return false;
        il.Offset = end;
        if (il.ReadByte() != (byte)ILOpCode.Throw) return false;
        RequireFrameworkMember(ctor);
        return true;
    }

    readonly Dictionary<MethodRef, Dictionary<int, int>> _throwGuards = new();

    Cond IsNullOrEmpty(Val s) => s.IsNullLiteral ? Cond.True
        : _s.Or(Smt.NullOf(s), _s.Compare("=", Text(s, "string.IsNullOrEmpty").Length, Smt.Const(0, 32)));

    void CheckArgumentGuard(Callee callee, Val value, Val? other, string? parameter, State st, Frame f, int pc)
    {
        Cond valid;
        if (callee.Key == NullGuard)
            valid = _s.Not(Smt.NullOf(value));
        else if (callee.Key == EmptyGuard)
            valid = _s.Not(IsNullOrEmpty(value));
        else if (callee.Key == WhiteGuard)
            valid = _s.Not(NullOrWhiteSpace(value, st, f));
        else
        {
            var slot = SlotOf(callee.MethodArgs.Length == 0 ? callee.Sig.ParameterTypes[0] : callee.MethodArgs[0]);
            value = StoreTo(value, slot);
            var bound = other == null ? Smt.Const(0, value.Width) : StoreTo(other, slot);
            valid = MethodName(callee.Key) switch
            {
                "ThrowIfZero" => _s.NonZero(value),
                "ThrowIfNegative" or "ThrowIfLessThan" => _s.Compare(slot.Signed ? "bvsge" : "bvuge", value, bound),
                "ThrowIfNegativeOrZero" or "ThrowIfLessThanOrEqual" => _s.Compare(slot.Signed ? "bvsgt" : "bvugt", value, bound),
                "ThrowIfGreaterThan" => _s.Compare(slot.Signed ? "bvsle" : "bvule", value, bound),
                "ThrowIfGreaterThanOrEqual" => _s.Compare(slot.Signed ? "bvslt" : "bvult", value, bound),
                "ThrowIfNotEqual" => _s.Compare("=", value, bound),
                "ThrowIfEqual" => _s.Not(_s.Compare("=", value, bound)),
                _ => throw new Unsupported("unknown integer guard")
            };
        }

        string name = Short(callee.Key) + (parameter is null ? "" : $"({parameter})");
        // An inline callback has no contract pass. Its guard must hold for
        // each invocation reached by the predicate, including short-circuit scans.
        if (TracksExceptions(f, pc))
        {
            if (callee.Key is NullGuard or EmptyGuard or WhiteGuard)
                ExceptionCheck(st, _s.Not(Smt.NullOf(value)), "System.ArgumentNullException", name, f, pc);
            if (callee.Key != NullGuard)
                ExceptionCheck(st, valid, callee.Key is EmptyGuard or WhiteGuard ? "System.ArgumentException" : "System.ArgumentOutOfRangeException", name, f, pc);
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
