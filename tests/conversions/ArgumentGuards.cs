using System;
using System.Diagnostics.Contracts;

static class IntegerGuards
{
    static void CheckIntegers(sbyte a, byte b, short c, ushort d, ulong e, nint f, nuint g)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(a);
        ArgumentOutOfRangeException.ThrowIfNegative(b);
        ArgumentOutOfRangeException.ThrowIfNegative(c);
        ArgumentOutOfRangeException.ThrowIfZero(d);
        ArgumentOutOfRangeException.ThrowIfNegative(e);
        ArgumentOutOfRangeException.ThrowIfNegative(f);
        ArgumentOutOfRangeException.ThrowIfZero(g);
        Contract.Assert(a >= 0 && c >= 0 && d != 0 && f >= 0 && g != 0);
    }

    [Prove]
    static void GuardBoundaries()
    {
        CheckIntegers(sbyte.MaxValue, byte.MaxValue, short.MaxValue, ushort.MaxValue,
            1UL << 63, 0, unchecked((nuint)(-1)));
    }

    [ProveFails("ThrowIfNegative(a)")]
    static void NegativeByte() => CheckIntegers(sbyte.MinValue, 1, 0, 1, 0, 0, 1);

    [ProveFails("ThrowIfNegative(c)")]
    static void NegativeShort() => CheckIntegers(0, 1, short.MinValue, 1, 0, 0, 1);

    [ProveFails("ThrowIfNegative(f)")]
    static void NegativeNative() => CheckIntegers(0, 1, 0, 1, 0, -1, 1);

    [ProveFails("ThrowIfZero(g)")]
    static void ZeroNative() => CheckIntegers(0, 1, 0, 1, 0, 0, 0);
}
