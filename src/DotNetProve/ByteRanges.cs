using System.Reflection;
using System.Reflection.Metadata.Ecma335;
using System.Diagnostics.Contracts;

// Validate array initializer ranges and the bit slices used by memory reads and writes.
[Pure]
static class ByteRanges
{
    public static bool InitializerToken(int field, int call)
    {
        Contract.Ensures(Contract.Result<bool>() == ((uint)field >> 24 == 4 && (uint)call >> 24 == 10));
        return (field >> 24) == (int)TableIndex.Field && (call >> 24) == (int)TableIndex.MemberRef;
    }

    public static bool CanRead(int rva, int section, int raw, int available, int size)
    {
        Contract.Ensures(Contract.Result<bool>() == (size > 0 && rva >= section && size <= available && (long)rva + size <=
            (long)section + raw));
        return size > 0 && InitializerRules.FitsSection(rva, section, raw, available, size);
    }

    public static bool StaticData(int flags, int arity, bool writable)
    {
        Contract.Ensures(Contract.Result<bool>() == (arity == 0 && (flags & 0x50) == 0x10 && (!writable || (flags & 0x20)
            != 0)));
        return InitializerRules.StaticStorage(flags, arity) && ((flags & (int)FieldAttributes.InitOnly) != 0 || !writable);
    }

    public static bool Blob(int flags, bool nested, int attributes, int interfaces, int overrides, int fields, int methods, int parameters)
    {
        Contract.Ensures(Contract.Result<bool>() == ((flags == 0x115 || flags == 0x100115) && nested && attributes == 0 &&
            interfaces == 0 && overrides == 0 && fields == 0 && methods == 0 && parameters == 0));
        return nested && InitializerRules.BlobLayout(flags)
            && (attributes | interfaces | overrides | fields | methods | parameters) == 0;
    }

    // The right branch must start exactly where the left branch ends.
    public static int Middle(int start, int length)
    {
        Contract.Requires(start >= 0 && length >= 2 && (long)start + length <= int.MaxValue);
        Contract.Ensures(Contract.Result<int>() > start && Contract.Result<int>() < (long)start + length);
        Contract.Ensures(Contract.Result<int>() == start + length / 2);
        Contract.Ensures(Contract.Result<int>() + (long)StorageLayout.RightHalf(start, length) == (long)start + length);
        return InitializerRules.Split(start, length);
    }

    // A negative result leaves the product symbolic.
    public static long KnownBytes(ulong count, int stride)
    {
        Contract.Ensures((Contract.Result<long>() == -1) == (count > uint.MaxValue || stride != 1 && stride != 2 && stride
            != 4 && stride != 8 && stride != 16));
        Contract.Ensures(Contract.Result<long>() == -1 || Contract.Result<long>() >= 0 && Contract.Result<long>() < (1L <<
            36) && (ulong)Contract.Result<long>() == count * (ulong)stride);
        return WordOperations.FitsOffset(count, stride) ? (long)WordOperations.ScaledBytes(count, stride) : -1;
    }

    public static bool InBounds(ulong offset, int bytes, ulong size)
    {
        Contract.Ensures(Contract.Result<bool>() == (bytes >= 0 && (ulong)bytes <= size && offset <= size - (ulong)bytes));
        return bytes >= 0 && MemoryRanges.FitsRegion(offset, (ulong)bytes, size);
    }

    // Each eight-bit slice lies between the current and the next byte boundary.
    public static int ByteLow(int index)
    {
        Contract.Requires(index >= 0 && index < int.MaxValue / 8);
        Contract.Ensures(Contract.Result<int>() == (long)index * 8);
        Contract.Ensures(Contract.Result<int>() + 7L == StorageLayout.ByteHigh(index));
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() + 8L <= int.MaxValue);
        return StorageLayout.Bits(index);
    }
}
