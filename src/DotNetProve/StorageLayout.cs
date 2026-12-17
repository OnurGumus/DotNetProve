using System;
using System.Diagnostics.Contracts;

// Logical field and row sizes must remain representable as SMT bit widths.
[Pure]
static class StorageLayout
{
    public static int Bits(int bytes)
    {
        Contract.Requires(bytes >= 0 && bytes <= int.MaxValue / 8);
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() / 8 == bytes && (Contract.Result<int>() & 7)
            == 0);
        return bytes << 3;
    }

    public static int ByteHigh(int index)
    {
        Contract.Requires(index >= 0 && index < int.MaxValue / 8);
        Contract.Ensures(Contract.Result<int>() == 8L * index + 7);
        return MachineRules.FieldHigh(index, 8);
    }

    // Reference rows carry a separate byte recording whether the element exists.
    public static int RowBytes(int size, bool valueType)
    {
        Contract.Ensures(Contract.Result<int>() == (size < 0 || size > int.MaxValue / 8 - (valueType ? 0 : 1) ? -1L :
            (long)size + (valueType ? 0 : 1)));
        if (!valueType) return MemoryRanges.FieldEnd(size, 8);
        return (uint)size <= int.MaxValue / 8 ? size : -1;
    }

    public static int ReferenceBytes(int width)
    {
        Contract.Requires(width == 16 || width == 32 || width == 64);
        Contract.Ensures(Contract.Result<int>() == (width == 16 ? 2 : width == 32 ? 4 : 8));
        return StorageLimits.StorageBytes(0, true, width);
    }

    // Physical bytes per array or list element. Only inline values ('s')
    // use their logical stride. String IDs ('t') and class rows ('r') model
    // the contents of a reference, which occupies one target pointer.
    public static int SequenceStride(int width, char kind, int logicalBytes)
    {
        Contract.Requires(width == 16 || width == 32 || width == 64);
        Contract.Requires(kind == 's' || kind == 't' || kind == 'r');
        Contract.Ensures(kind == 's' ? Contract.Result<int>() == logicalBytes : Contract.Result<int>() * 8L == width);
        return kind is 't' or 'r' ? ReferenceBytes(width) : logicalBytes;
    }

    public static ulong ArrayLimit(int width, bool zeroCore, ulong count, int stride)
    {
        Contract.Requires(width == 16 || width == 32 || width == 64);
        Contract.Requires(stride > 0);
        Contract.Ensures(Contract.Result<ulong>() <= count);
        Contract.Ensures(width != 64 || Contract.Result<ulong>() == count);
        // A bound that's too small can hide a legal reference array.
        Contract.Ensures(width == 64 || stride != width / 8 || Contract.Result<ulong>() == Math.Min(count,
            width == 16 ? ushort.MaxValue / 2UL : (uint.MaxValue - (zeroCore ? 0UL : 12UL)) / 4));
        ulong payload = StorageLimits.MaxPayload(width, zeroCore);
#if SELF_PROOF
        // Only a 32-bit CLR array reserves a 12-byte header in this model.
        Contract.Assert(payload == (width == 64 ? ulong.MaxValue : width == 16 ? ushort.MaxValue :
            zeroCore ? uint.MaxValue : uint.MaxValue - 12UL));
#endif
        ulong limit = StorageLimits.ElementLimit(width, count, payload, stride);
#if SELF_PROOF
        Contract.Assert(width == 64 || limit == Math.Min(count, payload / (ulong)stride));
#endif
        return limit;
    }

    public static bool TrackAllocation(int width, bool empty)
    {
        Contract.Ensures(!Contract.Result<bool>() == (empty || width == 64));
        return width != 64 && !empty;
    }

    public static bool SharedEmpty(bool share, bool known, ulong length)
    {
        Contract.Ensures(!Contract.Result<bool>() == (!share || known && length > 0));
        return share && (!known || length == 0);
    }

    public static bool TrackUse(int count, bool impossible, bool tracked)
    {
        Contract.Ensures(!Contract.Result<bool>() == (count <= 1 || impossible || !tracked));
        return count >= 2 && tracked && !impossible;
    }

    public static bool LaterAllocation(int id, int used, bool alreadySeen)
    {
        Contract.Ensures(!Contract.Result<bool>() == (id <= used || alreadySeen));
        return !alreadySeen && used < id;
    }

    public static bool GrowthCheck(int width, bool zeroCore)
    {
        Contract.Ensures(!Contract.Result<bool>() == (zeroCore || width != 32));
        return width == 32 && !zeroCore;
    }

    // The caller already checks count < maximum. Returning maximum means
    // growth adds no tighter constraint. Otherwise this is the last count
    // for which the old and replacement buffers fit together.
    public static ulong InputGrowthLimit(int width, bool zeroCore, int stride, ulong maximum)
    {
        Contract.Requires(stride > 0 && maximum <= int.MaxValue);
        Contract.Ensures(Contract.Result<ulong>() <= maximum);
        Contract.Ensures(width == 32 && !zeroCore || Contract.Result<ulong>() == maximum);
        Contract.Ensures(width != 32 || zeroCore ||
            Contract.Result<ulong>() + Math.Min(2 * Contract.Result<ulong>(), maximum) <= 4294967271U / (uint)stride);
        Contract.Ensures(width != 32 || zeroCore || Contract.Result<ulong>() == maximum ||
            Contract.Result<ulong>() + 1 + Math.Min(2 * (Contract.Result<ulong>() + 1), maximum) > 4294967271U / (uint)stride);
        if (!GrowthCheck(width, zeroCore)) return maximum;
        return Math.Min(maximum, StorageLimits.GrowthCount(stride, maximum));
    }

    public static bool CopyFits(ulong count, int stride, int size)
    {
        Contract.Ensures(Contract.Result<bool>() == (size > 0 && count <= uint.MaxValue && (stride == 1 || stride == 2 ||
            stride == 4 || stride == 8 || stride == 16) && count * (ulong)stride == (ulong)size));
        return size > 0 && WordOperations.FitsOffset(count, stride) &&
            WordOperations.ScaledBytes(count, stride) == (ulong)size;
    }

    public static int RightHalf(int start, int length)
    {
        Contract.Requires(start >= 0 && length >= 2 && (long)start + length <= int.MaxValue);
        Contract.Ensures(Contract.Result<int>() > 0 && Contract.Result<int>() < length);
        Contract.Ensures(2L * Contract.Result<int>() == length || 2L * Contract.Result<int>() == length + 1L);
        return start + length - InitializerRules.Split(start, length);
    }

    public static bool SameSpan(bool sameRegion, bool sameOffset, bool sameLength)
    {
        Contract.Ensures(!Contract.Result<bool>() == (!sameRegion || !sameLength || !sameOffset));
        return sameRegion && sameOffset && sameLength;
    }

    public static bool ArrayCopyElement(bool scalar, bool structure, int bits, int bytes)
    {
        Contract.Requires(bits >= 0 && bits % 8 == 0);
        Contract.Ensures(Contract.Result<bool>() == (scalar && !structure && (long)bytes * 8 == bits));
        return scalar && !structure && bits / 8 == bytes;
    }
}
