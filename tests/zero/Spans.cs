static class ZeroSpans
{
    [Prove]
    static bool Window(int start)
    {
        if (start < 0 || start > 4) return true;
        return System.MemoryExtensions.AsSpan(new int[8], start, 4).Length == 4;
    }

    [ProveFails("makes a span out of range")]
    static int Overrun() => System.MemoryExtensions.AsSpan(new int[8], 5, 4).Length;

    [Prove]
    static bool FollowsLibraryBody() => System.MemoryExtensions.AsSpan(new int[8]).Length == 8;
}
