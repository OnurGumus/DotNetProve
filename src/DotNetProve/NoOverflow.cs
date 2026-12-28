using System.Reflection.Metadata;

sealed partial class Proof
{
    // A handler or an exception contract can account for the thrown
    // exception, but the numeric operation still has to fit. Record it
    // before dispatch narrows the path. Explicit throws never enter here.
    void OverflowCheck(State st, Cond fits, string what, Frame f, int pc)
    {
        if (f.NoOverflow && TracksExceptions(f, pc))
            CheckBody(st, fits, what, f, pc);
        ExceptionCheck(st, fits, "System.OverflowException", what, f, pc);
    }

    // Small integer loads are promoted to int32 on the evaluation stack.
    static Val TypedInteger(Val value, Slot slot) =>
        slot is { Kind: 's', Number: NumberKind.Bits } && value.Width > 0
            ? value with { View = OverflowMath.StackView(slot.Bits, slot.StackWidth, slot.Signed) } : value;

    // The compiler may build a literal with conv.i8 even for ulong.
    // A direct store or return can recover the missing type for e.g.
    // (1UL << w) - 1. A conflicting interpretation needs both checks.
    static IntegerView ReceivingView(Frame f, BlobReader next)
    {
        if (next.RemainingBytes == 0) return IntegerView.Unknown;
        var op = (ILOpCode)next.ReadByte();
        if (op == ILOpCode.Ret) return f.ReturnView;
        int index = op switch
        {
            >= ILOpCode.Stloc_0 and <= ILOpCode.Stloc_3 => op - ILOpCode.Stloc_0,
            ILOpCode.Stloc_s => next.ReadByte(),
            _ => -1
        };
        if (index < 0 || index >= f.LocalSlots.Length) return IntegerView.Unknown;
        var slot = f.LocalSlots[index];
        return OverflowMath.StoreView(slot is { Kind: 's', Number: NumberKind.Bits }, slot.Bits, slot.Signed);
    }

    Val UncheckedArithmetic(State st, Frame f, int pc, string op, Val a, Val b, IntegerView destination, bool negate = false)
    {
        int width = a.Width;
        int wide = OverflowMath.ArithmeticBits(width, op == "bvmul");
        // Unchecked add, sub and mul have no .un variant. Ignore the
        // instruction that built a literal when choosing its interpretation.
        IntegerView views = OverflowMath.ArithmeticViews(negate, a.View, a.K != null, b.View, b.K != null, destination);
        Val result = _s.Binary(op, a, b) with { View = views };
        var trace = st.Trace;
        string operation = negate ? "neg" : op[2..];
        void Check(bool signed)
        {
            Val exact = _s.Binary(op, _s.Resize(a, wide, signed), _s.Resize(b, wide, signed));
            Cond fits = _s.Compare("=", _s.Resize(result, wide, signed), exact);
            if (signed && op == "bvmul" && width is 32 or 64 && _indices.Count == 0)
                _s.TrackSignedProduct(a, b, result, fits);
            if (trace != null)
            {
                st.Trace = trace;
                Record(st, new(pc, op, result with { View = ScalarLayout.ViewOf(signed) }, a, b));
            }
            CheckBody(st, fits, $"overflows (unchecked {operation}, {IntegerName(width, signed)})", f, pc);
        }
        if ((views & IntegerView.Signed) != 0) Check(true);
        if ((views & IntegerView.Unsigned) != 0) Check(false);
        if (trace != null && views == IntegerView.Both)
        {
            st.Trace = trace;
            Record(st, new(pc, op, result, a, b));
        }
        // Unchecked code continues with the wrapped bits, even on failure.
        return result;
    }

    static string IntegerName(int width, bool signed) => (signed ? "Int" : "UInt") + width;

    void CheckNarrowing(State st, Frame f, int pc, Val value, int bits, bool signed)
    {
        int wide = OverflowMath.ComparisonBits(value.Width, bits);
        Val target = _s.Resize(_s.Resize(value, bits, false), wide, signed);
        Cond Fits(bool sourceSigned) => _s.Compare("=", _s.Resize(value, wide, sourceSigned), target);
        Cond fits = value.View switch
        {
            IntegerView.Signed => Fits(true),
            IntegerView.Unsigned => Fits(false),
            _ => _s.And(Fits(true), Fits(false))
        };
        CheckBody(st, fits, $"overflows (unchecked conversion to {IntegerName(bits, signed)})", f, pc);
    }
}
