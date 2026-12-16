#if SELF_PROOF
using System.Reflection;
using System.Reflection.Metadata.Ecma335;

static partial class CallerProofs
{
    // The two metadata handles used by InitializeArray come from different
    // tables. Changing a row number must leave both handle kinds intact.
    [Prove]
    public static bool InitializerHandles(int field, int call)
    {
        const int fieldTag = (int)TableIndex.Field << 24;
        const int callTag = (int)TableIndex.MemberRef << 24;
        bool recognized = ByteRanges.InitializerToken(field, call);
        return recognized == (field == (fieldTag | (field & 0xffffff))
            && call == (callTag | (call & 0xffffff)));
    }

    // C# emits readonly fields. An F# field can omit initonly, so its
    // owner and the absence of an external writer still matter.
    [Prove]
    public static bool InitializerStorage(int flags, int arity, bool fsharp, bool external)
    {
        bool field = InitializerRules.DataField(flags, fsharp);
        bool readOnly = (flags & (int)FieldAttributes.InitOnly) != 0;
        bool stable = ByteRanges.StaticData(flags, arity, !readOnly && external);
        if (arity != 0 || !readOnly && external) return !stable;
        if (field) return stable;
        return stable == InitializerRules.StaticStorage(flags, arity);
    }

    // A valid size and packing cannot turn an unrelated type or one
    // with members, interfaces or attributes into plain storage.
    [Prove]
    public static bool InitializerBlob(int flags, bool nested, int attributes, int interfaces,
        int overrides, int fields, int methods, int parameters)
    {
        bool blob = ByteRanges.Blob(flags, nested, attributes, interfaces, overrides, fields, methods, parameters);
        if (!nested || (attributes | interfaces | overrides | fields | methods | parameters) != 0) return !blob;
        return blob == InitializerRules.BlobLayout(flags);
    }

    // The file-backed section and the view returned by GetSectionData
    // can end at different positions. Both must contain the entire read.
    [Prove]
    public static bool InitializerWindow(int rva, int section, int raw, int available, int size)
    {
        bool read = ByteRanges.CanRead(rva, section, raw, available, size);
        long offset = (long)rva - section;
        if (offset < 0 || raw < 0 || size <= 0 || size > available) return !read;
        return read == ByteRanges.InBounds((ulong)offset, size, (ulong)raw);
    }

    // Follow the same branch as the byte lookup. Its child must contain
    // the chosen byte and shrink, even when the parent length is odd.
    [Prove]
    public static bool InitializerLookup(int start, int length, int address)
    {
        Prove.Assume(start >= 0 && length >= 2 && (long)start + length <= int.MaxValue);
        Prove.Assume(address >= start && address < start + length);
        int mid = ByteRanges.Middle(start, length);
        int left = mid - start;
        int right = StorageLayout.RightHalf(start, length);
        if (left > right || right - left > 1 || (long)left + right != length) return false;
        int child = address < mid ? left : right;
        int index = address < mid ? address - start : address - mid;
        return child < length && index >= 0 && index < child;
    }

    // The symbolic path checks the size before subtracting it from the
    // region length. Reject a wrapped end even if its low bits look valid.
    [Prove]
    public static bool MemoryWindow(ulong offset, int bytes, ulong size)
    {
        bool concrete = ByteRanges.InBounds(offset, bytes, size);
        if (bytes < 0) return !concrete;
        ulong n = (ulong)bytes;
        bool symbolic = WordOperations.Compare("bvule", n, size, 64)
            && WordOperations.Compare("bvule", offset, unchecked(size - n), 64);
        ulong end = unchecked(offset + n);
        return symbolic == concrete && concrete == (end >= offset && end <= size);
    }

    // A known byte count replaces a 64-bit bvmul. Unsupported strides
    // and counts fall back to the expression, even for a zero product.
    [Prove]
    public static bool ScaledRegion(ulong count, int stride)
    {
        long bytes = ByteRanges.KnownBytes(count, stride);
        if (!WordOperations.FitsOffset(count, stride)) return bytes == -1;
        ulong product = WordOperations.Product(count, (ulong)stride);
        return bytes >= 0 && (ulong)bytes == product && product < (1UL << 36);
    }

    // For an arbitrary byte in a decimal, a skipped store must not be
    // the source of that byte. Addresses wrap at the end of the SMT word.
    [Prove]
    public static bool DecimalStore(ulong load, ulong store, int index)
    {
        Prove.Assume(index >= 0 && index < 16);
        bool overlap = MemoryRanges.DecimalOverlap(load, store);
        ulong address = unchecked(load + (ulong)index);
        if (!overlap) return unchecked(address - store) >= 16;
        return unchecked(load - store) < 16 || unchecked(store - load) < 16;
    }

    // A string slice can skip the content comparison only when its
    // region and both ends of the byte interval are identical.
    [Prove]
    public static bool TextSlice(int regionA, int regionB, ulong startA, ulong startB, int charsA, int charsB)
    {
        Prove.Assume(charsA >= 0 && charsB >= 0);
        bool same = StorageLayout.SameSpan(regionA == regionB, startA == startB, charsA == charsB);
        ulong endA = unchecked(startA + TextMemory.Bytes(charsA));
        ulong endB = unchecked(startB + TextMemory.Bytes(charsB));
        return same == (regionA == regionB && startA == startB && endA == endB);
    }

    // Concat adds the byte lengths before converting back to characters.
    // The result must fit both the target's address space and the CLR cap.
    [Prove]
    public static bool ConcatCapacity(int width, int first, int second)
    {
        Prove.Assume(width == 16 || width == 32 || width == 64);
        Prove.Assume(first >= 0 && second >= 0);
        ulong bytes = TextMemory.Bytes(first) + TextMemory.Bytes(second);
        bool fits = (bytes >> 1) <= StorageLimits.ConcatLimit(width);
        return fits == ((ulong)first + (ulong)second <= StorageLimits.MaxStringLength
            && WordOperations.WrapOffset(bytes, width) == bytes);
    }
}
#endif
