using System;
using System.Diagnostics.Contracts;

// Concrete bit-vector operations used by the SMT constant folder.
// Wider bit-vectors stay symbolic, but Mask also handles their low word.
[Pure]
static class ConstantBits
{
#if SELF_PROOF
    // Independent formulations for comparison. Only the self-proof assembly
    // contains these methods. The production contracts define their inputs.
    static ulong ReferenceMask(int w) =>
        w == 0 ? 0UL : w >= 64 ? ulong.MaxValue : ulong.MaxValue >> (64 - w);

    static long ReferenceSignExtend(ulong k, int w)
    {
        ulong mask = ReferenceMask(w);
        ulong sign = 1UL << (w - 1);
        return (long)((k & sign) == 0 ? k & mask : k | ~mask);
    }

    static bool ReferenceCanFold(ulong x, ulong y, int w)
    {
        ulong mask = ReferenceMask(w);
        ulong divisor = y & mask;
        if (divisor == 0) return false;
        return divisor != mask || (x & mask) != (1UL << (w - 1));
    }

    [Pure, NoOverflow, Deterministic, EquivalentTo(nameof(ReferenceMask))]
#endif
    public static ulong Mask(int w)
    {
        Contract.Requires(w >= 0);
        Contract.Ensures(Contract.Result<ulong>() ==
            (w == 0 ? 0UL : w >= 64 ? ulong.MaxValue : ulong.MaxValue >> (64 - w)));

        return w >= 64 ? ulong.MaxValue : (1UL << w) - 1;
    }

#if SELF_PROOF
    [NoOverflow, Deterministic, EquivalentTo(nameof(ReferenceSignExtend))]
#endif
    public static long SignExtend(ulong k, int w)
    {
        Contract.Requires(w >= 1 && w <= 64);
        Contract.Ensures(((ulong)Contract.Result<long>() & Mask(w)) == (k & Mask(w)));
        Contract.Ensures(((ulong)Contract.Result<long>() & ~Mask(w)) ==
            ((k & (1UL << (w - 1))) == 0 ? 0UL : ~Mask(w)));

        return w >= 64 ? (long)k : (long)(k << (64 - w)) >> (64 - w);
    }

    // Truncate or extend a constant word. Preserve all shared low bits,
    // replicate only the source sign bit and clear bits above the result.
    public static ulong ResizeWord(ulong value, int source, int target, bool signed)
    {
        Contract.Requires(source >= 1 && source <= 64);
        Contract.Requires(target >= 1 && target <= 64);
        Contract.Ensures((Contract.Result<ulong>() & ~Mask(target)) == 0);
        Contract.Ensures((Contract.Result<ulong>() & Mask(source)) ==
            (value & Mask(source) & Mask(target)));
        Contract.Ensures((Contract.Result<ulong>() & ~Mask(source)) ==
            (signed && (value & (1UL << (source - 1))) != 0 ? Mask(target) & ~Mask(source) : 0UL));

        ulong extended = signed ? (ulong)SignExtend(value, source) : value & Mask(source);
        return extended & Mask(target);
    }

    // A signed division or remainder can throw on zero or MinValue / -1.
#if SELF_PROOF
    [NoOverflow, Deterministic, EquivalentTo(nameof(ReferenceCanFold))]
#endif
    public static bool CanFoldSignedDivision(ulong x, ulong y, int w)
    {
        Contract.Requires(w >= 1 && w <= 64);
        Contract.Ensures(Contract.Result<bool>() ==
            ((y & Mask(w)) != 0 && !((x & Mask(w)) == (1UL << (w - 1)) && (y & Mask(w)) == Mask(w))));

        long divisor = SignExtend(y, w);
        return divisor != 0 && !(divisor == -1 && SignExtend(x, w) == SignExtend(1UL << (w - 1), w));
    }

    // SMT shifts by the width or more leave just copies of the sign bit.
    public static long ArithmeticShiftRight(ulong x, ulong count, int w)
    {
        Contract.Requires(w >= 1 && w <= 64);
        Contract.Ensures(count >= (ulong)w ||
            Contract.Result<long>() == SignExtend(x >> (int)count, w - (int)count));
        Contract.Ensures(count < (ulong)w ||
            Contract.Result<long>() == ((x & (1UL << (w - 1))) == 0 ? 0L : -1L));

        return SignExtend(x, w) >> (int)Math.Min(count, (ulong)w - 1);
    }
}
