using System;
using System.Collections.Generic;
using System.Linq;
using System.Text;

// Only the verifier reads these methods. Do not execute the allocations.
public static class LiveStorage
{
    const int Block = 0x60000000;

    [Prove]
    static int ThreeLiveArrays()
    {
        var a = new byte[Block];
        var b = new byte[Block];
        var c = new byte[Block];
        return a[0] + b[0] + c[0];
    }

    [Prove]
    static int InterveningAllocation()
    {
        var a = new byte[Block];
        var b = new byte[Block];
        var c = new byte[Block];
        int first = a[0];
        var d = new byte[1];
        return first + b[0] + c[0] + d[0];
    }

    [Prove]
    static int ReuseAfterLastRead()
    {
        var a = new byte[Block];
        var b = new byte[Block];
        int first = a[0];
        var c = new byte[Block];
        return first + b[0] + c[0];
    }

    [Prove]
    static int SameArrayTwice()
    {
        var a = new byte[Block];
        var alias = a;
        var b = new byte[Block];
        return a[0] + alias[1] + b[0];
    }

    [Prove]
    static int BranchReads(bool first)
    {
        var a = new byte[Block];
        var b = new byte[Block];
        var c = new byte[Block];
        int x = first ? a[0] : b[0];
        return x + c[0];
    }

    [Prove]
    static int SavedRefRead()
    {
        ref byte first = ref (new byte[Block])[0];
        var b = new byte[Block];
        var c = new byte[Block];
        return first + b[0] + c[0];
    }

    [Prove]
    static int SavedRefWrite()
    {
        ref byte first = ref (new byte[Block])[0];
        var b = new byte[Block];
        var c = new byte[Block];
        first = 1;
        return b[0] + c[0];
    }

    [Prove]
    static int SpanMetadata()
    {
        Span<byte> a = new byte[Block];
        var b = new byte[Block];
        var c = new byte[Block];
        return a.IsEmpty ? 0 : a.Length + b[0] + c[0];
    }

    [Prove]
    static int DecodeSpan()
    {
        ReadOnlySpan<byte> a = new byte[Block];
        var b = new byte[Block];
        var c = new byte[Block];
        return Encoding.Unicode.GetString(a).Length + b[0] + c[0];
    }

    [Prove]
    static int CountSpanChars()
    {
        ReadOnlySpan<byte> a = new byte[Block];
        var b = new byte[Block];
        var c = new byte[Block];
        return Encoding.Unicode.GetCharCount(a) + b[0] + c[0];
    }

    [Prove]
    static int CountSpanBytes()
    {
        ReadOnlySpan<char> a = new char[Block / 2];
        var b = new byte[Block];
        var c = new byte[Block];
        return Encoding.Unicode.GetByteCount(a) + b[0] + c[0];
    }

    [Prove]
    static int DecodeEmptySpan()
    {
        ReadOnlySpan<byte> a = new byte[Block].AsSpan(0, 0);
        var b = new byte[Block];
        var c = new byte[Block];
        return Encoding.Unicode.GetString(a).Length + b[0] + c[0];
    }

    [Prove]
    static int LiveCopy()
    {
        Span<byte> to = new byte[Block];
        Span<byte> from = new byte[Block];
        var c = new byte[Block];
        from.CopyTo(to);
        return c[0];
    }

    [Prove]
    static bool TryLiveCopy(bool enough)
    {
        Span<byte> to = new byte[Block];
        Span<byte> from = new byte[Block];
        var c = new byte[Block];
        return from.TryCopyTo(to.Slice(0, enough ? Block : 0)) == enough && c[0] == 0;
    }

    [Prove]
    static bool NoCopy(bool empty)
    {
        Span<byte> to = new byte[Block];
        Span<byte> from = new byte[Block];
        var c = new byte[Block];
        return from.Slice(0, empty ? 0 : Block).TryCopyTo(to.Slice(0, 0)) == empty && c[0] == 0;
    }

    [Prove]
    static int ReadAfterTry(bool enough)
    {
        Span<byte> to = new byte[Block];
        Span<byte> from = new byte[Block];
        var c = new byte[Block];
        from.TryCopyTo(to.Slice(0, enough ? Block : 0));
        return to[0] + c[0];
    }

    [Prove]
    static bool CompareLiveSpans(bool sameLength)
    {
        ReadOnlySpan<byte> a = new byte[Block];
        ReadOnlySpan<byte> b = new byte[Block];
        var c = new byte[Block];
        return a.SequenceEqual(b.Slice(0, sameLength ? Block : 1)) == sameLength && c[0] == 0;
    }

    [Prove]
    static bool ShorterThanPrefix()
    {
        ReadOnlySpan<byte> a = new byte[Block];
        ReadOnlySpan<byte> b = new byte[Block];
        var c = new byte[Block];
        return !a.Slice(1).StartsWith(b) && c[0] == 0;
    }

    [Prove]
    static int SearchSpan()
    {
        ReadOnlySpan<byte> a = new byte[Block];
        var b = new byte[Block];
        var c = new byte[Block];
        return a.IndexOf((byte)1) + b[0] + c[0];
    }

    // Two payloads plus two 12-byte headers reach exactly 2^32.
    const int Half = 0x1ffffffd;

    [Prove]
    static int CopyNeedsBothArrays() => new int[Half].AsSpan().ToArray().Length;

    [Prove]
    static int CopyBelowLimit() => new int[Half - 1].AsSpan().ToArray().Length;

    [Prove]
    static bool SummarizedUse()
    {
        var a = new int[Half];
        var b = new int[Half];
        return a.Any() && b.Any();
    }

    [Prove]
    static bool ImplicitNullSpan()
    {
        ReadOnlySpan<byte> span = (byte[]?)null;
        return span.IsEmpty;
    }

    [Prove]
    static int SymbolicCopy(int count)
    {
        Prove.Assume(count >= 0 && count <= Half);
        return new int[count].AsSpan().ToArray().Length;
    }

    [Prove]
    static int Combined16BitPayload()
    {
        var a = new byte[32767];
        var b = new byte[32767];
        var c = new byte[2];
        return a.Length + b.Length + c.Length;
    }

    [Prove]
    static int ReferenceArrayWidths()
    {
        var rows = new ArrayAllocationLimits.LargeRow[0x10000000];
        var refs = new string[0x20000000];
        return rows.Length + refs.Length;
    }

    // The 16-bit model has room for 32,767 references. Logical string
    // IDs take four bytes and LargeRow has two longs plus a presence byte.
    [Prove] static bool StringCapacityFits() => new List<string>(32767).Count == 0;
    [Prove] static bool StringCapacityTooLarge() => new List<string>(32768).Count == 0;
    [Prove] static bool IntCapacityTooLarge() => new List<int>(16384).Count == 0;

    [ProveFails("returns false")]
    static bool MissingStringInput(string[] items) => items.Length != 32767;

    [Prove]
    static int LastReferencePair()
    {
        var rows = new ArrayAllocationLimits.LargeRow[16383];
        var strings = new string[16384];
        return rows.Length + strings.Length;
    }

    [Prove]
    static int ExtraReferencePair()
    {
        var rows = new ArrayAllocationLimits.LargeRow[16384];
        var strings = new string[16384];
        return rows.Length + strings.Length;
    }

    [Prove]
    static int TwoReferenceArrays()
    {
        var a = new string[Half];
        var b = new string[Half];
        return a.Length + b.Length;
    }

    [Prove]
    static void GrowInput(List<int> items)
    {
        if (items.Count == 0x18000000) items.Add(1);
    }

    [Prove]
    static void InsertInput(List<int> items)
    {
        if (items.Count == 0x18000000) items.Insert(0, 1);
    }

    // Three times Count times four bytes plus 24 header bytes must fit.
    const int LastGrowth = 357913939;

    [Prove]
    static void GrowSmallerInput(List<int> items)
    {
        if (items.Count == LastGrowth) items.Add(1);
    }

    [Prove]
    static void GrowPastLimit(List<int> items)
    {
        if (items.Count == LastGrowth + 1) items.Add(1);
    }

    [Prove]
    static void GrowAfterClear(List<int> items)
    {
        items.Clear();
        items.Add(1);
    }

    [Prove]
    static void GrowCappedBytes(List<byte> items)
    {
        if (items.Count == 0x60000000) items.Add(1);
    }
}
