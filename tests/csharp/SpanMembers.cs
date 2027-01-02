// Span members and MemoryExtensions over spans of numbers, Array.Copy:
// modelled as .NET defines them (what they write, when they throw).
#nullable enable
using System;
using System.Diagnostics.Contracts;

namespace System
{
    static class MemoryExtensions
    {
        public static Span<T> AsSpan<T>(int[] a) => default;
        [ProveFails("skipped: an unrecognized implementation")]
        static bool LocalSpanLength() => AsSpan<int>(new int[1]).Length == 1;
    }
}

public static class SpanMemberSpecs
{
    [Prove] static bool AsSpanWrites(int[] a) { if (a.Length == 0) return true; var s = a.AsSpan(); s[0] = 1; return a[0] == 1; }
    [Prove] static bool AsSpanFrom(int[] a) { if (a.Length < 2) return true; return a.AsSpan(1).Length == a.Length - 1; }
    [ProveFails("makes a span out of range")] static int AsSpanPast(int[] a) => a.AsSpan(1).Length;
    [ProveFails("makes a span out of range")] static int CtorPast(int[] a) => new Span<int>(a, 1, 2).Length;
    [Prove] static bool NullAsSpan() { int[]? a = null; return a.AsSpan().Length == 0; }
    [Prove] static bool StringAsSpan(string t) => t.AsSpan().Length == t.Length;
    [Prove] static bool EmptyIsEmpty() => Span<int>.Empty.Length == 0 && ReadOnlySpan<byte>.Empty.IsEmpty;

    // Roslyn stores the source slice in a local and takes its address
    // to call CopyTo. Check the character written at any chosen index.
    [Prove, NoThrow, NoOverflow]
    static bool CopySpanInLoop(string text, int k)
    {
        Prove.Assume(0 <= k && k < text.Length && text.Length <= 10000);
        var copy = new char[text.Length];
        for (int i = 0; i < text.Length; i++)
        {
            Prove.Invariant(0 <= i && i <= text.Length);
            Prove.Invariant(i <= k || copy[k] == text[k]);
            Prove.Modifies(copy, 0, copy.Length);
            Prove.Decreases(text.Length - i);
            text.AsSpan(i, 1).CopyTo(copy.AsSpan(i));
        }
        return copy[k] == text[k];
    }

    [ProveFails("writes outside loop Prove.Modifies")]
    static void SpanOutsideLoopFrame(int[] a)
    {
        Prove.Assume(a != null && a.Length == 2);
        for (int i = 0; i < 2; i++)
        {
            Prove.Invariant(0 <= i && i <= 2);
            Prove.Modifies(a, 0, 1);
            Prove.Decreases(2 - i);
            a.AsSpan(i, 1).Fill(7);
        }
    }

    [ProveFails("copies a span to a shorter one")]
    static void ShortLoopDestination(string text)
    {
        Prove.Assume(text.Length == 1);
        var copy = new char[1];
        for (int i = 0; i < text.Length; i++)
        {
            Prove.Invariant(0 <= i && i <= text.Length);
            Prove.Decreases(text.Length - i);
            text.AsSpan(i, 1).CopyTo(copy.AsSpan(i + 1));
        }
    }

    // Reading Length takes the address, too. Neither read below is
    // dominated by a fresh assignment in the same block.
    [ProveFails("skipped: an annotated loop changing a non-numeric local or argument")]
    static bool SpanAfterLoop(int[] a)
    {
        Prove.Assume(a != null && a.Length == 2);
        var current = a.AsSpan();
        for (int i = 0; i < 2; i++)
        {
            Prove.Invariant(0 <= i && i <= 2);
            Prove.Decreases(2 - i);
            current = a.AsSpan(i);
        }
        return current.Length == 2;
    }

    [ProveFails("skipped: an annotated loop changing a non-numeric local or argument")]
    static bool SpanStoreBypassed(string text)
    {
        Prove.Assume(text.Length == 2);
        var current = text.AsSpan();
        for (int i = 0; i < 2; i++)
        {
            Prove.Invariant(0 <= i && i <= 2);
            Prove.Decreases(2 - i);
            if (i == 0) current = text.AsSpan(1);
            if (i == 1 && current.Length == 1) return false;
        }
        return true;
    }

    [ProveFails("writes outside Prove.Modifies")] static void FillOutsideFrame(int[] a)
    {
        Contract.Requires(a.Length > 0);
        Prove.Modifies(a, 0, 0);
        a.AsSpan().Fill(1);
    }
    [Prove] static void FillInsideFrame(int[] a)
    {
        Contract.Requires(a.Length > 0);
        Prove.Modifies(a, 0, 1);
        a.AsSpan(0, 1).Clear();
    }
    [Prove] static void FailedCopyPreservesFrame(int[] a)
    {
        Contract.Requires(a.Length > 0);
        Prove.Modifies(a, 0, 0);
        a.AsSpan().TryCopyTo(a.AsSpan(0, 0));
    }

    // Fill and Clear write the span, and only it.
    [Prove] static bool StoreAndFillAllBytes(ulong value)
    {
        var a = new ulong[3];
        a[0] = value;
        a.AsSpan(1, 2).Fill(~value);
        return a[0] == value && a[1] == ~value && a[2] == ~value;
    }

    [Prove] static bool FillPart(int[] a)
    {
        if (a.Length < 3) return true;
        int first = a[0];
        a.AsSpan(1, 1).Fill(-2);
        return a[0] == first && a[1] == -2;
    }
    [ProveFails("returns false")] static bool FillPastIt(int[] a)
    {
        if (a.Length < 3) return true;
        a.AsSpan(1, 1).Fill(5);
        return a[2] == 5;
    }
    [Prove] static bool ClearBytes(Span<long> s) { Prove.Assume(s.Length < 4); s.Clear(); return s.Length < 2 || s[1] == 0; }

    // CopyTo: as memmove, overlapping too; to a shorter span it throws.
    [Prove] static bool CopyOverlap(int[] a)
    {
        if (a.Length < 3) return true;
        int x = a[0], y = a[1];
        a.AsSpan(0, 2).CopyTo(a.AsSpan(1));
        return a[1] == x && a[2] == y && a[0] == x;
    }
    [ProveFails("copies a span to a shorter one")] static void CopyShort(Span<int> a, Span<int> b) => a.CopyTo(b);
    [Prove] static bool TryCopy(int[] a, int[] b)
    {
        bool ok = a.AsSpan().TryCopyTo(b);
        return ok == (a.Length <= b.Length) && (!ok || a.Length == 0 || b[0] == a[0]);
    }

    [ProveFails("skipped: a possibly shared empty array")]
    static bool EmptyCopiesDiffer() => Span<int>.Empty.ToArray() != Span<int>.Empty.ToArray();
    [ProveFails("skipped: a possibly shared empty array")]
    static bool CopiesDiffer(Span<int> s) => s.Length > 10 || s.ToArray() != s.ToArray();

    [ProveFails("copies a span longer than")]
    static bool OversizeSpanCopy(Span<byte> s) => s.Length != int.MaxValue || s.ToArray().Length == s.Length;

    [ProveFails("copies a span longer than")]
    static bool OversizeByteView(Span<byte> s, int[] a)
    {
        if (a.Length == 0 || s.Length != 2_147_483_600) return true;
        byte old = s[0];
        a[0] = 0;
        return old == s[0] || s.ToArray().Length == s.Length;
    }

    [Prove] static bool DecimalFill()
    {
        decimal[] a = new decimal[1];
        a.AsSpan().Fill(1m);
        return a.AsSpan().ToArray()[0] == 1m;
    }
    [ProveFails("skipped: SequenceEqual on decimal spans")]
    static bool DecimalSeq(Span<decimal> s) => s.SequenceEqual(s);

    // A nonempty span gives a fresh array. Writing it leaves the span.
    [Prove] static bool ToArrayCopies(int[] a)
    {
        if (a.Length == 0) return true;
        int[] c = a.AsSpan().ToArray();
        c[0] = a[0] + 1;
        return c.Length == a.Length && a[0] != c[0];
    }

    // SequenceEqual, StartsWith, IndexOf, Contains.
    [Prove] static bool SeqSelf(ReadOnlySpan<int> a) => a.SequenceEqual(a);
    [ProveFails("returns false")] static bool SeqAny(ReadOnlySpan<int> a, ReadOnlySpan<int> b) => a.SequenceEqual(b);
    [Prove] static bool SeqLengths(ReadOnlySpan<int> a, ReadOnlySpan<int> b) => !a.SequenceEqual(b) || a.Length == b.Length;
    [Prove] static bool SeqShort(int[] a)
    {
        if (a.Length != 2) return true;
        int[] b = { a[0], a[1] };
        return a.AsSpan().SequenceEqual(b);
    }
    [Prove] static bool Starts(ReadOnlySpan<char> s) => !s.StartsWith("ab") || s[1] == 'b';
    [ProveFails("returns false")] static bool StartsWrong(ReadOnlySpan<char> s) => !s.StartsWith("ab") || s.Length == 2;
    [Prove] static bool Found(ReadOnlySpan<int> a) { int i = a.IndexOf(7); return i == -1 || a[i] == 7; }
    [ProveFails("returns false")] static bool FoundFirst(ReadOnlySpan<int> a) => a.IndexOf(7) <= 0;
    // Of a known length: exactly the first, or -1.
    [Prove] static bool FoundShort(int x)
    {
        int[] a = { x, 9, 9 };
        return a.AsSpan().IndexOf(9) == (x == 9 ? 0 : 1) && a.AsSpan().Contains(9) && (x == 4 || a.AsSpan().IndexOf(4) == -1);
    }
    // Of a length not known: -1 says none holds it.
    [Prove] static bool NotFoundUnknown(ReadOnlySpan<int> a) => a.IndexOf(7) != -1 || a.Length == 0 || a[0] != 7;
    [ProveFails("returns false")] static bool NotFoundOther(ReadOnlySpan<int> a) => a.IndexOf(7) != -1 || a.Length == 0 || a[0] != 8;

    // Reverse.
    [Prove] static bool Reversed(int[] a)
    {
        if (a.Length != 3) return true;
        int x = a[0], z = a[2];
        a.AsSpan().Reverse();
        return a[0] == z && a[2] == x;
    }

    // Array.Copy: as memmove; out of range or null, it throws.
    [Prove] static bool ArrayCopy(int[] a)
    {
        if (a.Length == 0) return true;
        var b = new int[a.Length];
        Array.Copy(a, b, a.Length);
        return b[0] == a[0];
    }
    [ProveFails("copies an array out of range")] static void ArrayCopyPast(int[] a, int[] b) => Array.Copy(a, b, 1);
    [ProveFails("passes null to Array.Copy")] static void ArrayCopyNull(int[]? a, int[] b) => Array.Copy(a!, b, 0);
    [ProveFails("passes null to Array.Copy")]
    static bool NullCopyStops()
    {
        Array.Copy(null!, new int[1], 0);
        Span<int> unreachable = stackalloc int[1];
        return unreachable.IsEmpty;
    }

    [Prove] static void EmptySpanPermutation(byte[] a)
    {
        Prove.EnsuresPermutation(a);
        a.AsSpan(0, 0).Clear();
        Span<byte>.Empty.CopyTo(a.AsSpan());
        a.AsSpan().TryCopyTo(Span<byte>.Empty);
    }

    [Prove] static void FailedTryCopyPermutation(byte[] a)
    {
        Contract.Requires(a.Length > 1);
        Prove.EnsuresPermutation(a);
        a.AsSpan().TryCopyTo(a.AsSpan(1));
    }

    [ProveFails("breaks Prove.EnsuresPermutation")]
    static void ShiftIsNotPermutation(byte[] a)
    {
        Contract.Requires(a.Length == 3 && a[0] != a[2]);
        Prove.EnsuresPermutation(a);
        a.AsSpan(0, 2).CopyTo(a.AsSpan(1));
    }

    [Prove] static void SelfCopyPermutation(byte[] a)
    {
        Prove.EnsuresPermutation(a);
        a.AsSpan().CopyTo(a.AsSpan());
        Array.Copy(a, a, a.Length);
    }

    [ProveFails("writes outside Prove.Modifies")]
    static void SelfCopyOutsideFrame(byte[] a)
    {
        Contract.Requires(a.Length > 0);
        Prove.Modifies(a, 0, 0);
        a.AsSpan().CopyTo(a.AsSpan());
    }

    [Prove] static void ReversePermutation(byte[] a)
    {
        Prove.EnsuresPermutation(a);
        a.AsSpan().Reverse();
    }

    static Span<T> MakeGenericSpan<T>(T[] a) => new Span<T>(a);
    [Prove] static bool GenericSpanLength(int[] a) => MakeGenericSpan(a).Length == a.Length;

    [Prove] static bool ArrayCopyRange(int[] a, int[] b)
    {
        if (a.Length < 2 || b.Length < 3) return true;
        Array.Copy(a, 1, b, 2, 1);
        return b[2] == a[1];
    }
}
