#nullable enable
using System.Collections.Generic;
using System.Diagnostics.Contracts;

static class PredicateReads
{
    [Prove, NoThrow]
    static bool LastIndexOfList(List<long> values)
    {
        if (values.Count == 0) return true;
        long last = values[values.Count - 1];
        return Contract.ForAll(0, values.Count, i => i + 1 != values.Count || last == values[i]);
    }

    [Prove, NoThrow]
    static bool ContainsNewItem(int value)
    {
        var values = new List<int> { 0, value };
        return Contract.Exists(0, values.Count, i => values[i] == value);
    }

    [ProveFails("indexes a list out of range")]
    static void IndexPastCount()
    {
        var values = new List<int> { 7 };
        _ = Contract.ForAll(0, values.Count, i => values[i + 1] == 7);
    }

    [ProveFails("skipped: lambda writes memory")]
    static bool WritesInPredicate()
    {
        var values = new List<int> { 7 };
        return Contract.ForAll(0, values.Count, i => { values[i] = 8; return true; });
    }

    static int Opposite(int[] a, int[] b)
    {
        int i = 0;
        while (i < a.Length && i < b.Length && a[i] != b[b.Length - 1 - i]) i++;
        return i;
    }

    [Prove, NoThrow]
    static bool OppositeDirections(int[] a, int[] b)
    {
        int n = Opposite(a, b);
        return n >= 0 && n <= a.Length && n <= b.Length &&
            (n == a.Length || n == b.Length || a[n] == b[b.Length - 1 - n]) &&
            Contract.ForAll(0, n, i => a[i] != b[b.Length - 1 - i]);
    }

    static bool NoValley(int[] a)
    {
        for (int i = 1; i < a.Length - 1; i++)
            if (a[i] < a[i - 1] && a[i + 1] > a[i]) return false;
        return true;
    }

    [Prove, NoThrow]
    static bool NoLocalMinimum(int[] a) => NoValley(a) == Contract.ForAll(0, a.Length,
        i => i == 0 || i == a.Length - 1 || a[i] >= a[i - 1] || a[i] >= a[i + 1]);

    [ProveFails("returns false")]
    static bool BoundedValley(int[] a)
    {
        Prove.UpTo(a.Length, 4);
        Prove.Assume(a.Length == 4 && a[0] == 0 && a[1] == 5 && a[2] == 0 && a[3] == 1);
        return NoValley(a);
    }

    static int FirstOverIndex(int[] a)
    {
        int low = 0, high = a.Length;
        while (low < high)
        {
            int i = low + (high - low) / 2;
            if (a[i] <= i) low = i + 1;
            else high = i;
        }
        return low;
    }

    [Prove, NoThrow]
    static bool IndexPartition(int[] a)
    {
        Prove.Assume(Contract.ForAll(0, a.Length, i => i == 0 || a[i - 1] < a[i]));
        int k = FirstOverIndex(a);
        return k >= 0 && k <= a.Length &&
            Contract.ForAll(0, k, i => a[i] <= i) && Contract.ForAll(k, a.Length, i => a[i] > i);
    }

    // An empty sample cannot witness this domain. Retry without it.
    [Prove, NoThrow]
    static bool NonemptyPartition(int[] a)
    {
        Prove.Assume(a.Length > 0 && Contract.ForAll(0, a.Length, i => a[i] > i));
        return FirstOverIndex(a) == 0;
    }
}
