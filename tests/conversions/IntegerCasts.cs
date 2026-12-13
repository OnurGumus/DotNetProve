using System;

static class IntegerCasts
{
    [Prove]
    static bool ExtendAfterNarrowing(long x) =>
        (int)(sbyte)x == ((int)x << 24 >> 24) && (int)(ushort)x == ((int)x & 65535);

    [Prove]
    static bool WidenUnsigned(uint x) => checked((long)x) >= 0 && (ulong)x == ((ulong)(long)(int)x & uint.MaxValue);

    [Prove]
    static bool NativeRoundTrip(nuint x) => checked((nuint)(ulong)x) == x;

    [Prove]
    static bool SignedNativeRoundTrip(nint x) => checked((nint)(long)x) == x;

    [ProveFails("overflows (checked conversion)")]
    static nint UnsignedToNative(ulong x)
    {
        Prove.Assume(x == ulong.MaxValue);
        return checked((nint)x);
    }

    [ProveFails("overflows (checked conversion)")]
    static nuint NegativeToNative(long x)
    {
        Prove.Assume(x == -1);
        return checked((nuint)x);
    }

    [ProveFails("overflows (checked conversion)")]
    static long UnsignedToSigned64(ulong x)
    {
        Prove.Assume(x == 1UL << 63);
        return checked((long)x);
    }

    [ProveFails("overflows (checked conversion)")]
    static ulong SignedToUnsigned64(long x)
    {
        Prove.Assume(x == -1);
        return checked((ulong)x);
    }

    // A throwing conversion never reaches its comparison. A different
    // input to the same cast may still reach a failing return.
    [ProveFails("overflows (checked conversion)")]
    static bool ThrowingCast(int x)
    {
        Prove.Assume(x == 256);
        return checked((byte)x) != 0;
    }

    [ProveFails("overflows (checked conversion)|returns false")]
    static bool MixedCastPaths(int x)
    {
        Prove.Assume(x == 256 || x == 1);
        return checked((byte)x) != 1;
    }

    static long NativeMax() => (long)((ulong)unchecked((nuint)(-1)) >> 1);

    [Prove]
    static bool NativeEndpoints(long x)
    {
        long max = NativeMax();
        Prove.Assume(x == -max - 1 || x == max);
        return (long)checked((nint)x) == x;
    }

    [ProveFails("overflows (checked conversion)")]
    static nint AboveNativeMax(ulong x)
    {
        Prove.Assume(x == (ulong)NativeMax() + 1);
        return checked((nint)x);
    }

    [Prove]
    static bool SaturateAtUInt64(double x) => !(x >= 18446744073709551616.0) || (ulong)x == ulong.MaxValue;

    [Prove]
    static bool SaturateAtInt64(double x) => !(x <= -9223372036854775808.0) || (long)x == long.MinValue;

    [Prove]
    static bool LastUnsignedDecimal(decimal x) => x != 18446744073709551615m || (ulong)x == ulong.MaxValue;

    [ProveFails("overflows (decimal conversion)")]
    static ulong DecimalPastUInt64(decimal x)
    {
        Prove.Assume(x == 18446744073709551616m);
        return (ulong)x;
    }
}
