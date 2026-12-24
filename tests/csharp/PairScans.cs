#nullable enable
using System.Diagnostics.Contracts;

static class PairScanChecks
{
    static bool Inversion(int[] a)
    {
        for (int i = 1; i < a.Length; i++)
            for (int j = 0; j < i; j++)
                if (a[i] < a[j]) return true;
        return false;
    }

    [Prove, NoThrow]
    static bool EarlierLarger(int[] a) =>
        Inversion(a) == Contract.Exists(0, a.Length, j =>
            Contract.Exists(j + 1, a.Length, i => a[j] > a[i]));

    static bool AllBelow(int[] a, int[] b)
    {
        foreach (int x in a)
            foreach (int y in b)
                if (x >= y) return false;
        return true;
    }

    [Prove, NoThrow]
    static bool Separated(int[] a, int[] b) =>
        AllBelow(a, b) == Contract.ForAll(0, b.Length, j =>
            Contract.ForAll(0, a.Length, i => a[i] < b[j]));

    [Prove, NoThrow]
    static bool SharedSource(int[] a) => AllBelow(a, a) == (a.Length == 0);

    // Each row can have a different witness. A single shared column
    // would incorrectly rule out two distinct values.
    [ProveFails("returns false")]
    static bool DifferentColumns(int[] a)
    {
        Prove.Assume(a.Length >= 2 && a[0] == 0 && a[1] == 1);
        return Inversion(a) || !Contract.ForAll(0, a.Length, i =>
            Contract.Exists(0, a.Length, j => a[i] == a[j]));
    }

    // Only the last pair fails, beyond the three-element witness search.
    // The explicit bound should retain exact execution.
    [ProveFails("returns false")]
    static bool LastPair(int[] a)
    {
        Prove.UpTo(a.Length, 4);
        Prove.Assume(a.Length == 4 && a[0] == 0 && a[1] == 1 && a[2] == 3 && a[3] == 2);
        return !Inversion(a);
    }
}
