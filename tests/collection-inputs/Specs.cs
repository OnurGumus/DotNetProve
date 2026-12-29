using System;
using System.Diagnostics.Contracts;
using System.Collections.Generic;

static class Inputs
{
    static int Prefix(int[] a)
    {
        Contract.Requires(a != null);
        Contract.Ensures(Contract.Result<int>() <= a.Length);
        int i = 0;
        while (i < a.Length && (a[i] == 0 || a[i] == 1))
        {
            Prove.Invariant(i >= 0 && i <= a.Length);
            Prove.Decreases((long)a.Length - i);
            i++;
        }
        return i;
    }

    [ProveFails("breaks its Ensures")] static int WrongPrefix(int[] a)
    {
        Contract.Requires(a != null);
        Contract.Ensures(Contract.Result<int>() < a.Length);
        int i = 0;
        while (i < a.Length && (a[i] == 0 || a[i] == 1))
        {
            Prove.Invariant(i >= 0 && i <= a.Length);
            Prove.Decreases((long)a.Length - i);
            i++;
        }
        return i;
    }

    [Prove] static bool Text(List<string> a) { Contract.Requires(a != null); return a.Count >= 0; }
    [Prove] static bool Numbers(List<int> a) { Contract.Requires(a != null); return a.Count >= 0; }
    [Prove] static bool Links(List<Uri> a) { Contract.Requires(a != null); return a.Count >= 0; }

    [Prove] static bool Segment(int[] a)
    {
        Contract.Requires(a != null && a.Length > 3);
        return new ArraySegment<int>(a, 1, 2).Count == 2;
    }

    [ProveFails("returns false")]
    static bool NoNulls(List<string> a)
    {
        Contract.Requires(a != null && a.Count > 0);
        return a[0] != null;
    }

    [Prove] static bool Append(List<string> a, string item)
    {
        Contract.Requires(a != null && a.Count < 10);
        int n = a.Count;
        a.Add(item);
        a.Add(null);
        return a.Count == n + 2 && a[n] == item && a[n + 1] == null;
    }

    [ProveFails("returns false")]
    static bool Alias(List<string> a, List<string> b)
    {
        Contract.Requires(a != null && b != null && a.Count < 10);
        int before = b.Count;
        a.Add("new");
        return b.Count == before;
    }

    [ProveFails("Math.Sign of NaN")] static int NaN(double x) => Math.Sign(x);
    [Prove] static bool View(int[] a, int x)
    {
        Contract.Requires(a != null && a.Length >= 4);
        var part = new ArraySegment<int>(a, 1, 2);
        part[1] = x;
        var view = part.AsSpan();
        view[0] = x;
        return part.Array == a && part.Offset == 1 && view.Length == 2 && a[1] == x &&
            part[0] == x && a[2] == x && part.AsSpan(1, 1)[0] == x && new ArraySegment<int>(a).Count == a.Length;
    }

    [ProveFails("outside the array")]
    static int Beyond() => new ArraySegment<int>(new int[2], 1, 2).Count;

    [ProveFails("indexes a segment out of range")]
    static int AtEnd() => new ArraySegment<int>(new int[3], 1, 1)[1];

    [Prove] static bool Sign(double d) { Contract.Requires(!double.IsNaN(d)); return Math.Sign(d) <= 1; }
    [ProveFails("digits outside")] static double BadDigits() => Math.Round(1.25, 16);
    [ProveFails("null array")] static int NullArray() => new ArraySegment<int>(null).Count;
    [Prove] static bool Round() => Math.Round(1.0, 2) == 1.0;

    [ProveFails("skipped: an annotated loop changing a span or array by address")]
    static bool ResetSegment(int[] a)
    {
        Contract.Requires(a != null && a.Length > 0);
        var part = new ArraySegment<int>(a);
        int i = 0;
        while (i < 1)
        {
            Prove.Invariant(i >= 0 && i <= 1);
            Prove.Decreases(1L - i);
            part = default;
            i++;
        }
        return part.Count == a.Length;
    }
}
