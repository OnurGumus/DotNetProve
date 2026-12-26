// Global types that share the names used for primitive signatures.
public struct SByte { public long Large; }
public struct UInt64 { public byte Small; }

public static class ArrayAllocationLimits
{
    [ProveFails("longer than Array.MaxLength")]
    static int ExcessiveByteCount() => new byte[int.MaxValue].Length;

    // These allocations are never executed. Their payloads (or the
    // minimum object size) cannot fit a 32-bit target.
    [Prove] static int Exceeds16BitPayload() => new byte[65536].Length;

    [ProveFails("returns false|reads an array length outside the signed 16-bit range")]
    static bool NegativeArrayLength() => new byte[50000].Length < 0;
    [ProveFails("returns false|reads an array length outside the signed 16-bit range")]
    static bool MissingLongInput(byte[] a) => a.Length != 50000;
    [ProveFails("returns false|reads an array length outside the signed 16-bit range")]
    static bool MissingLongAlias(byte[] a, byte[] b) => a != b || a.Length != 50000;

    [Prove] static int HeaderReachesFourGiB() => new int[0x3ffffffd].Length;
    [Prove] static int NoSpaceForHeader() => new int[0x3fffffff].Length;
    [Prove] static int FourGiBArray() => new int[0x40000000].Length;
    [Prove] static int FourGiBList() => new System.Collections.Generic.List<long>(0x20000000).Count;
    [Prove] static bool CopyListLength(System.Collections.Generic.List<long> items) =>
        items.ToArray().Length == items.Count;

    // The last representable 32-bit count fits until one more element is added.
    [Prove] static void GrowFullList(System.Collections.Generic.List<long> items)
    {
        if (items.Count == 0x1ffffffe) items.Add(1);
    }

    [Prove] static int FourGiBReferences() => new string[0x40000000].Length;
    [Prove] static bool CopyVectorLength(int[] a) => new int[a.Length].Length == a.Length;
    [Prove] static bool CopyStringLength(string[] a) => new string[a.Length].Length == a.Length;
    public sealed record SmallRow(byte Flag);
    public sealed record LargeRow(long First, long Second);
    public readonly record struct TwoInts(int First, int Second);
    [System.Runtime.InteropServices.StructLayout(System.Runtime.InteropServices.LayoutKind.Sequential, Size = 16)]
    public struct PaddedRow { public byte Flag; }

    [Prove] static int FourGiBRows() => new SmallRow[0x40000000].Length;
    [Prove] static int FourGiBValues() => new TwoInts[0x20000000].Length;
    [Prove] static int PaddedRowAllocation() => new PaddedRow[0x10000000].Length;
    [Prove] static bool SmallPaddedRows() => (new PaddedRow[3])[2].Flag == 0;
    [ProveFails("returns false")]
    static bool MissingPaddedWrite() => (new PaddedRow[3])[0].Flag != 0;

    // Both actual arrays fit. Their combined upper bound does not.
    [Prove] static int LivePaddedRows()
    {
        var a = new PaddedRow[40000];
        var b = new PaddedRow[40000];
        return a[0].Flag + b[0].Flag;
    }

    [Prove] static int EmptyPaddedRows() => new PaddedRow[0].Length;
    [Prove] static bool CopyRowLength(LargeRow[] rows) => new SmallRow[rows.Length].Length == rows.Length;
    // With a 12-byte header the last 32-bit reference count is 0x3ffffffc.
    // The two class layouts differ, but each array slot holds one pointer.
    [ProveFails("returns false")]
    static bool LastRowInput(LargeRow[] rows) => rows.Length != 0x3ffffffc;
    [Prove] static int LastRowAllocation() => new LargeRow[0x3ffffffc].Length;
    [Prove] static int NextRowAllocation() => new SmallRow[0x3ffffffd].Length;

    [ProveFails("returns false")]
    static bool LongRowInput(LargeRow[] rows) => rows.Length != 0x10000000;
    [ProveFails("returns false")]
    static bool LongRowAlias(LargeRow[] left, LargeRow[] right) => left != right || left.Length != 0x10000000;

    public struct WideRow { public SByte Value; }
    public struct NarrowRow { public UInt64 Value; }
    [ProveFails("skipped: ambiguous element type SByte")]
    static int DisguisedWideRow() => new WideRow[0x20000000].Length;
    [ProveFails("skipped: ambiguous element type UInt64")]
    static bool DisguisedNarrowRow(NarrowRow[] rows) => rows.Length != 0x20000000;
    [ProveFails("skipped: ambiguous element type UInt64")]
    static bool DisguisedRowAlias(NarrowRow[] a, NarrowRow[] b) => a != b || a.Length != 0x20000000;

    [Prove] static long[] WiderCopy(byte[] a) => new long[a.Length];
}
