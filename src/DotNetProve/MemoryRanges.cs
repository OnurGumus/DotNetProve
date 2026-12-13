using System.Diagnostics.Contracts;

// Concrete arithmetic for the prover's logical layout. SMT paths use
// the same widths and keep their original symbolic bounds checks.
[Pure]
static class MemoryRanges
{
    // The layout and every extraction from it need an Int32 bit width.
    public static int FieldEnd(int start, int bits)
    {
        Contract.Ensures(Contract.Result<int>() ==
            (start < 0 || bits <= 0 || bits % 8 != 0 || 8L * start + bits > int.MaxValue
                ? -1L : start + bits / 8L));

        if (start < 0 || bits <= 0 || (bits & 7) != 0 || start > int.MaxValue / 8 - bits / 8)
            return -1;
        return start + bits / 8;
    }

    // For array lengths and indices, widen before scaling. These are
    // the supported element widths in bytes, including decimal.
    public static ulong ByteOffset(uint index, int stride)
    {
        Contract.Requires(stride == 1 || stride == 2 || stride == 4 || stride == 8 || stride == 16);
        Contract.Ensures(Contract.Result<ulong>() ==
            (stride == 1 ? index : stride == 2 ? (ulong)index << 1 : stride == 4 ? (ulong)index << 2 :
                stride == 8 ? (ulong)index << 3 : (ulong)index << 4));

        return (ulong)index * (uint)stride;
    }

    public static bool FitsRegion(ulong start, ulong bytes, ulong size)
    {
        Contract.Ensures(Contract.Result<bool>() ==
            (unchecked(start + bytes) >= start && unchecked(start + bytes) <= size));

        return bytes <= size && start <= size - bytes;
    }

    // Decimal stores occupy 16 consecutive addresses. SMT addresses
    // wrap modulo 2^64, so also account for crossing the last address.
    public static bool DecimalOverlap(ulong a, ulong b)
    {
        Contract.Ensures(Contract.Result<bool>() ==
            ((a >= b ? a - b : b - a) <= 15 || (a >= b ? a - b : b - a) > ulong.MaxValue - 15));

        return unchecked(a - b) < 16 || unchecked(b - a) < 16;
    }
}
