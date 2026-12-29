namespace System
{
    static class MemoryExtensions
    {
        static int IndexOf(ReadOnlySpan<byte> span, byte value) => 42;

        [ProveFails("skipped: an unrecognized implementation")]
        static bool LocalIndex(ReadOnlySpan<byte> a) => IndexOf(a, 1) < a.Length;
    }
}
