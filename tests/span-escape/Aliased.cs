using System;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

static class Aliased
{
    static ReadOnlySpan<byte> Bytes => new byte[] { 1, 2, 3, 4 };
    static ReadOnlySpan<int> Words => new[] { 1, 2, 3, 4 };

    static void WriteByte() => MemoryMarshal.GetReference(Bytes) = 0;
    static void WriteWord() => Unsafe.AsRef(in Words[0]) = 0;

    [ProveFails("skipped: potentially writable")]
    static bool SharedBytes() => Bytes[0] == 1;

    [ProveFails("skipped: potentially writable")]
    static bool SharedWords() => Words[0] == 1;

    [ProveFails("skipped: potentially writable")]
    static bool SharedArray() => new byte[] { 1, 2, 3, 4 }[0] == 1;
}
