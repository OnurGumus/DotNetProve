public static class ArrayAllocationLimits
{
    [ProveFails("longer than Array.MaxLength")]
    static int ExcessiveByteCount() => new byte[int.MaxValue].Length;

    // These allocations are never executed. Their payloads (or the
    // minimum object size) cannot fit a 32-bit target.
    [Prove] static int HeaderReachesFourGiB() => new int[0x3ffffffd].Length;
    [Prove] static int NoSpaceForHeader() => new int[0x3fffffff].Length;
    [Prove] static int FourGiBArray() => new int[0x40000000].Length;
    [Prove] static int FourGiBList() => new System.Collections.Generic.List<long>(0x20000000).Count;
    [Prove] static int FourGiBReferences() => new string[0x40000000].Length;
    [Prove] static bool CopyVectorLength(int[] a) => new int[a.Length].Length == a.Length;
    [Prove] static bool CopyStringLength(string[] a) => new string[a.Length].Length == a.Length;
    [Prove] static long[] WiderCopy(byte[] a) => new long[a.Length];
}
