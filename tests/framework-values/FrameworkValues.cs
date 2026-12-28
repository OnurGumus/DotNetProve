using System;
using System.Diagnostics.Contracts;
using System.Numerics;

static class FrameworkValues
{
    static ReadOnlySpan<byte> Table => new byte[] { 1, 2, 3, 4 };
    static ReadOnlySpan<int> Ints => new[] { 1, 2, 3, 4 };
    static ReadOnlySpan<byte> Text => "abcd"u8;

    [Prove] static bool Bytes(int i) { Contract.Requires(i >= 0 && i < 4); return Table[i] <= 4; }
    [Prove] static bool Length() => Table.Length == 4;
    [Prove] static bool Literal() => Text[1] == (byte)'b';
    [Prove] static bool Numbers(int i) { Contract.Requires(i >= 0 && i < 4); return Ints[i] <= 4; }

    [Prove]
    static bool PlainArray(int i)
    {
        Contract.Requires(i >= 0 && i < 4);
        var t = new byte[] { 1, 2, 3, 4 };
        return t[i] <= 4;
    }

    [ProveFails("returns false")] static bool WrongEntry() => Ints[2] == 4;
    [ProveFails("out of range")] static bool PastEnd() => Text[4] == 0;

    [Prove] static bool BitConv(byte[] b)
    {
        Contract.Requires(b != null && b.Length >= 4);
        return BitConverter.ToInt32(b, 0) == BitConverter.ToInt32(b, 0);
    }

    [Prove] static bool ToByte(int x)
    {
        Contract.Requires(x >= 0 && x <= 255);
        return Convert.ToByte(x) == x;
    }

    [Prove] static bool ToInt(long x)
    {
        Contract.Requires(x >= 0 && x <= 255);
        return Convert.ToInt32(x) == x;
    }

    [ProveFails("overflows")] static bool TooLarge() => Convert.ToByte(256) == 0;
    [ProveFails("overflows")] static bool Negative() => Convert.ToUInt64(-1) == 0;
    [ProveFails("overflows")] static bool TooWide() => Convert.ToInt32(long.MaxValue) == 0;
    [ProveFails("range")] static bool ShortBuffer() => BitConverter.ToInt32(new byte[3], 0) == 0;
    [Prove] static bool ByteOrder() => BitConverter.ToInt32(new byte[] { 1, 2, 3, 4 }, 0) == 0x04030201;

    [Prove] static bool BitPositions(uint x) => x == 0
        ? BitOperations.LeadingZeroCount(x) == 32 && BitOperations.TrailingZeroCount(x) == 32 && BitOperations.Log2(x) == 0
        : BitOperations.Log2(x) + BitOperations.LeadingZeroCount(x) == 31 &&
          BitOperations.TrailingZeroCount(x) <= BitOperations.Log2(x);

    [ProveFails("null byte array")] static bool MissingBuffer() => BitConverter.ToInt32(null, 0) == 0;
    [ProveFails("overflows")] static bool AnyByte(int x) => Convert.ToByte(x) == x;
    [ProveFails("overflows")] static bool AnyInt(long x) => Convert.ToInt32(x) == x;
    [ProveFails("out of range")] static bool AnyBuffer(byte[] b)
    {
        Contract.Requires(b != null);
        return BitConverter.ToInt32(b, 0) == BitConverter.ToInt32(b, 0);
    }
}
