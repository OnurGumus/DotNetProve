using System.Diagnostics.Contracts;
using static System.Reflection.Metadata.ILOpCode;

// Integer destinations of conv.* and conv.ovf.*. The proof compares
// named opcodes with their byte encodings. Zero means no integer target.
[Pure]
static class IntegerConversions
{
#if SELF_PROOF
    static int EncodedBits(int op, int nativeWidth) => op switch
    {
        0x67 or 0x82 or 0x86 or 0xb3 or 0xb4 or 0xd2 => 8,
        0x68 or 0x83 or 0x87 or 0xb5 or 0xb6 or 0xd1 => 16,
        0x69 or 0x6d or 0x84 or 0x88 or 0xb7 or 0xb8 => 32,
        0x6a or 0x6e or 0x85 or 0x89 or 0xb9 or 0xba => 64,
        0x8a or 0x8b or 0xd3 or 0xd4 or 0xd5 or 0xe0 => nativeWidth,
        _ => 0
    };
#endif

    public static int TargetBits(int op, int nativeWidth)
    {
        Contract.Requires(op >= 0 && op <= ushort.MaxValue);
        Contract.Requires(nativeWidth == 16 || nativeWidth == 32 || nativeWidth == 64);
#if SELF_PROOF
        Contract.Ensures(Contract.Result<int>() == EncodedBits(op, nativeWidth));
#endif
        return op switch
        {
            (int)Conv_i1 or (int)Conv_u1 or (int)Conv_ovf_i1 or (int)Conv_ovf_u1
                or (int)Conv_ovf_i1_un or (int)Conv_ovf_u1_un => 8,
            (int)Conv_i2 or (int)Conv_u2 or (int)Conv_ovf_i2 or (int)Conv_ovf_u2
                or (int)Conv_ovf_i2_un or (int)Conv_ovf_u2_un => 16,
            (int)Conv_i4 or (int)Conv_u4 or (int)Conv_ovf_i4 or (int)Conv_ovf_u4
                or (int)Conv_ovf_i4_un or (int)Conv_ovf_u4_un => 32,
            (int)Conv_i8 or (int)Conv_u8 or (int)Conv_ovf_i8 or (int)Conv_ovf_u8
                or (int)Conv_ovf_i8_un or (int)Conv_ovf_u8_un => 64,
            (int)Conv_i or (int)Conv_u or (int)Conv_ovf_i or (int)Conv_ovf_u
                or (int)Conv_ovf_i_un or (int)Conv_ovf_u_un => nativeWidth,
            _ => 0,
        };
    }

    public static bool SignedTarget(int op)
    {
        Contract.Requires(op >= 0 && op <= ushort.MaxValue);
        Contract.Ensures(Contract.Result<bool>() == (op >= 0x67 && op <= 0x6a ||
            op >= 0x82 && op <= 0x85 || op == 0x8a || op == 0xb3 || op == 0xb5 ||
            op == 0xb7 || op == 0xb9 || op == 0xd3 || op == 0xd4));

        return op is (int)Conv_i1 or (int)Conv_i2 or (int)Conv_i4 or (int)Conv_i8 or (int)Conv_i
            or (int)Conv_ovf_i1 or (int)Conv_ovf_i2 or (int)Conv_ovf_i4 or (int)Conv_ovf_i8 or (int)Conv_ovf_i
            or (int)Conv_ovf_i1_un or (int)Conv_ovf_i2_un or (int)Conv_ovf_i4_un or (int)Conv_ovf_i8_un or (int)Conv_ovf_i_un;
    }

    // The .un suffix changes the input interpretation, independently
    // of whether the checked conversion produces a signed result.
    public static bool CheckedUnsignedSource(int op)
    {
        Contract.Requires(op >= 0 && op <= ushort.MaxValue);
        Contract.Ensures(Contract.Result<bool>() == (op >= 0x82 && op <= 0x8b));

        return op is >= (int)Conv_ovf_i1_un and <= (int)Conv_ovf_u_un;
    }

    // Byte and short results are promoted to int32. A native result
    // stays native even when a pointer occupies just 16 bits.
    public static int StackBits(int op, int nativeWidth)
    {
        Contract.Requires(op >= 0 && op <= ushort.MaxValue);
        Contract.Requires(nativeWidth == 16 || nativeWidth == 32 || nativeWidth == 64);
#if SELF_PROOF
        Contract.Ensures(Contract.Result<int>() == (EncodedBits(op, 0) == 0 ? EncodedBits(op, nativeWidth) :
            EncodedBits(op, 0) == 64 ? 64 : 32));
#endif
        int bits = TargetBits(op, nativeWidth);
        if (bits == 0 || op is (int)Conv_i or (int)Conv_u or (int)Conv_ovf_i or (int)Conv_ovf_u
            or (int)Conv_ovf_i_un or (int)Conv_ovf_u_un)
            return bits;
        return bits < 32 ? 32 : bits;
    }

    // Endpoint bit patterns for saturating casts. The exclusive upper
    // bound is Maximum + 1 in unbounded arithmetic, including for UInt64.
    public static ulong Minimum(int bits, bool signed)
    {
        Contract.Requires(bits >= 1 && bits <= 64);
        Contract.Ensures(Contract.Result<ulong>() ==
            (signed ? ConstantBits.Mask(bits) ^ ConstantBits.Mask(bits - 1) : 0UL));

        return signed ? 1UL << (bits - 1) : 0;
    }

    public static ulong Maximum(int bits, bool signed)
    {
        Contract.Requires(bits >= 1 && bits <= 64);
        Contract.Ensures(Contract.Result<ulong>() ==
            (signed ? (1UL << (bits - 1)) - 1 : bits == 64 ? ulong.MaxValue : (1UL << bits) - 1));

        return ConstantBits.Mask(bits) >> (signed ? 1 : 0);
    }
}
