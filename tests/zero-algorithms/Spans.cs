using System;

static class Spans
{
    [Prove] static bool SpanLength(string s) => s.AsSpan().Length == s.Length;
    [Prove] static bool SpanChar(string s) => s.Length == 0 || s.AsSpan()[0] == s[0];
    [Prove] static bool ByteIndexOf(byte[] a) => a.AsSpan().IndexOf((byte)1) < a.Length;
    [Prove] static bool RoByteIndexOf(ReadOnlySpan<byte> a) => a.IndexOf((byte)1) < a.Length;
    [Prove] static bool CombineParts() => Path.Combine("a", "b").Length == 3;
    [Prove] static bool PathContents() => Path.Combine("a", "b") == "a/b" || Path.Combine("a", "b") == "a\\b";
    [Prove] static bool Root() => Path.Combine("a", "/b") == "/b" && Path.Combine("a/", "b") == "a/b";
    [Prove] static bool Empty() => Path.Combine("a", "") == "a" && Path.Combine("", "b") == "b";

    [ProveFails("returns false")] static bool WrongPath() => Path.Combine("/a", "/b") == "/a/b";
    [ProveFails("returns false")] static bool LastMatch() =>
        new byte[3].AsSpan().IndexOf((byte)0) == 2;
}
