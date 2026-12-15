using System.Diagnostics.Contracts;
using System.Reflection;
using System.Reflection.Metadata;

// The contracts use CLI metadata encodings independently of the reflection enums.
[Pure]
static class InitializerRules
{
    public static bool DataField(int flags, bool fsharp)
    {
        Contract.Ensures(Contract.Result<bool>() == (flags == 0x133 || fsharp && flags == 0x113));
        const FieldAttributes data = FieldAttributes.Assembly | FieldAttributes.Static | FieldAttributes.HasFieldRVA;
        return flags == (int)(data | FieldAttributes.InitOnly) || fsharp && flags == (int)data;
    }

    public static bool StaticStorage(int flags, int arity)
    {
        Contract.Ensures(Contract.Result<bool>() ==
            (arity == 0 && (flags & 0x10) != 0 && (flags & 0x40) == 0));
        return arity == 0 && (flags & (int)(FieldAttributes.Static | FieldAttributes.Literal)) == (int)FieldAttributes.Static;
    }

    public static bool BlobLayout(int flags)
    {
        Contract.Ensures(Contract.Result<bool>() == (flags == 0x115 || flags == 0x100115));
        const TypeAttributes storage = TypeAttributes.NestedAssembly | TypeAttributes.ExplicitLayout | TypeAttributes.Sealed;
        return (flags & ~(int)TypeAttributes.BeforeFieldInit) == (int)storage;
    }

    public static int IntegerBytes(byte code, int remaining)
    {
        Contract.Ensures(Contract.Result<int>() ==
            (remaining != 0 ? 0 : code == 6 ? 2 : code == 8 ? 4 : code == 10 ? 8 : 0));
        return remaining == 0 ? code switch
        {
            (byte)SignatureTypeCode.Int16 => 2,
            (byte)SignatureTypeCode.Int32 => 4,
            (byte)SignatureTypeCode.Int64 => 8,
            _ => 0
        } : 0;
    }

    public static int PackedSize(int packing, int size)
    {
        Contract.Ensures(Contract.Result<int>() ==
            (packing >= 0 && packing <= 128 && (packing & (packing - 1)) == 0 ? size : 0));
        return packing is 0 or 1 or 2 or 4 or 8 or 16 or 32 or 64 or 128 ? size : 0;
    }

    public static bool FitsSection(int rva, int start, int rawBytes, int available, int size)
    {
        Contract.Requires(size > 0);
        Contract.Ensures(Contract.Result<bool>() ==
            (rva >= start && size <= available && (long)rva + size <= (long)start + rawBytes));
        return size <= available && rva >= start && rawBytes >= 0
            && MemoryRanges.FitsRegion((ulong)((long)rva - start), (ulong)size, (ulong)rawBytes);
    }

    // Keep both recursive byte lookups nonempty and strictly smaller.
    public static int Split(int start, int length)
    {
        Contract.Requires(start >= 0 && length >= 2 && (long)start + length <= int.MaxValue);
        Contract.Ensures(start < Contract.Result<int>() && Contract.Result<int>() < start + length);
        Contract.Ensures(2L * (Contract.Result<int>() - start) <= length
            && 2L * (Contract.Result<int>() - start) >= length - 1);
        return start + length / 2;
    }
}
