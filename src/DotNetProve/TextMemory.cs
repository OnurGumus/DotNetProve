using System;
using System.Diagnostics.Contracts;

// UTF-16 storage, byte retrieval and the size of the prefix included in a witness.
[Pure]
static class TextMemory
{
    public static ulong Bytes(int chars)
    {
        Contract.Requires(chars >= 0);
        Contract.Ensures(Contract.Result<ulong>() == (ulong)chars + (ulong)chars && Contract.Result<ulong>() <=
            uint.MaxValue);
        return MemoryRanges.ByteOffset((uint)chars, 2);
    }

    public static uint Offset(int index, bool high)
    {
        Contract.Requires(index >= 0);
        Contract.Ensures(Contract.Result<uint>() / 2 == (uint)index && ((Contract.Result<uint>() & 1) != 0) == high);
        return (uint)Bytes(index) + (high ? 1U : 0U);
    }

    public static byte Octet(char code, bool high)
    {
        Contract.Ensures((int)Contract.Result<byte>() == (high ? code / 256 : code % 256));
        return unchecked((byte)(high ? code >> 8 : code));
    }

    public static char Decode(byte low, byte high)
    {
        Contract.Ensures((Contract.Result<char>() & 255) == low && Contract.Result<char>() / 256 == high);
        return (char)(low | high << 8);
    }

    // A longer constructed string retains its length but has no enumerated byte facts.
    public static ulong StoredBytes(ulong length)
    {
        Contract.Ensures(length > 64 ? Contract.Result<ulong>() == 0 : Contract.Result<ulong>() == length + length);
        Contract.Ensures(Contract.Result<ulong>() <= 128);
        return length <= 64 ? Bytes((int)length) : 0;
    }

    public static int Prefix(int length, int budget)
    {
        Contract.Requires(length >= 0 && budget >= 0);
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= length && Contract.Result<int>() <=
            budget);
        Contract.Ensures(Contract.Result<int>() == length || Contract.Result<int>() == budget);
        return Math.Min(length, budget);
    }

    public static int UserString(int token)
    {
        Contract.Ensures((uint)Contract.Result<int>() <= 0xffffff && (Contract.Result<int>() | (token & ~0xffffff)) ==
            token);
        return token & 0xffffff;
    }

    public static long DisplayBytes(int count, int stride)
    {
        Contract.Requires(count >= 0 && stride >= 0);
        Contract.Ensures(Contract.Result<long>() == (long)stride * count && Contract.Result<long>() >= 0);
        return (long)count * stride;
    }
}
