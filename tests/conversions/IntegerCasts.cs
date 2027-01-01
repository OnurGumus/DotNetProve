using System;

static class IntegerCasts
{
    // Widening the operand leaves room for the magnitude of Int32.MinValue.
    [Prove]
    static bool WidenBeforeAbs(int x) =>
        Math.Abs((long)x) == (x < 0 ? -(long)x : x);

    [ProveFails("overflows (Math.Abs of MinValue)")]
    static bool WidenAfterAbs(int x) => (long)Math.Abs(x) == Math.Abs((long)x);

    [Prove]
    static bool GuardedAbs64(long x)
    {
        Prove.Assume(x != long.MinValue);
        return Math.Abs(x) == (x < 0 ? checked(-x) : x);
    }

    [ProveFails("overflows (Math.Abs of MinValue)")]
    static bool UnguardedAbs64(long x) => Math.Abs(x) >= 0;

    [Prove]
    static bool ExtendAfterNarrowing(long x) =>
        (int)(sbyte)x == ((int)x << 24 >> 24) && (int)(ushort)x == ((int)x & 65535);

    [Prove]
    static bool WidenUnsigned(uint x) => checked((long)x) >= 0 && (ulong)x == ((ulong)(long)(int)x & uint.MaxValue);

    // Just above the midpoint between adjacent floats. Going through
    // double loses the low bit, leaving an exact tie that rounds down.
    [Prove]
    static bool UnsignedSingleRounding(ulong x)
    {
        Prove.Assume(x == (1UL << 63) + (1UL << 39) + 1);
        return (float)x > (float)(double)x;
    }

    [Prove]
    static bool NativeRoundTrip(nuint x) => checked((nuint)(ulong)x) == x;

    [Prove]
    static bool SignedNativeRoundTrip(nint x) => checked((nint)(long)x) == x;

    // A ushort is zero-extended on load, then subtraction operates on Int32.
    // In particular, subtracting one from zero produces -1 without overflow.
    [Prove, NoOverflow]
    static bool ShortDifference(ushort value)
    {
        var values = new ushort[] { value };
        int difference = values[0] - 1;
        return difference == value - 1 && difference >= -1 && difference <= 65534;
    }

    // A native load must retain its width even when a short would promote.
    [ProveFails("overflows (checked arithmetic)")]
    static nint NativeArraySum(nint value)
    {
        Prove.Assume((long)value == NativeMax());
        var values = new nint[] { value };
        return checked(values[0] + values[0]);
    }

    [NoOverflow, ProveFails("overflows (unchecked conversion to UInt8")]
    static int NarrowThenPromote(int value)
    {
        Prove.Assume(value == 256);
        return (byte)value;
    }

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

    // The loaded CoreLib can have been built for a different architecture.
    [Prove]
    static bool NativePointerSizes()
    {
        long max = NativeMax();
        int bytes = max == short.MaxValue ? 2 : max == int.MaxValue ? 4 : 8;
        return IntPtr.Size == bytes && UIntPtr.Size == bytes;
    }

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

    // Identical all-one bits denote different integers at the conversion boundary.
    [Prove]
    static bool DecimalSourceSign(long signed, ulong unsigned)
    {
        Prove.Assume(signed == -1 && unsigned == ulong.MaxValue);
        // A decimal literal for UInt64.MaxValue also calls Decimal(UInt64).
        // Construct its 64 one bits directly so the oracle uses a different path.
        decimal expected = new decimal(-1, -1, 0, false, 0);
        return Convert.ToDecimal(signed) == -1m && Convert.ToDecimal(unsigned) == expected;
    }

    // Check the truncated value. Both endpoints are excluded.
    [Prove]
    static bool CheckedByteWindow(double x)
    {
        Prove.Assume(x > -1 && x < 256);
        byte value = checked((byte)x);
        return (x >= 0 || value == 0) && (x < 255 || value == 255);
    }

    [ProveFails("overflows (checked conversion)")]
    static byte PastByteWindow(double x)
    {
        Prove.Assume(x == 256);
        return checked((byte)x);
    }

    [Prove]
    static bool FullDecimalScale(decimal x) => Math.Round(x, 28) == x;

    [ProveFails("decimal rounding digits outside 0..28")]
    static decimal PastDecimalScale(decimal x) => Math.Round(x, 29);

    [ProveFails("overflows (decimal conversion)")]
    static ulong DecimalPastUInt64(decimal x)
    {
        Prove.Assume(x == 18446744073709551616m);
        return (ulong)x;
    }
}
