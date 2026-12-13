using System;
using System.Collections.Generic;
using System.Linq;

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
