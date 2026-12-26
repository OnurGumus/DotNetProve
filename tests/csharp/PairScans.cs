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

// The two neighbors of the middle must occur on opposite sides.
// A later improvement to the first endpoint leaves the old pair intact.
static class OrderedTailChecks
{
    static bool Falling(int[] values)
    {
        int high = int.MinValue, pair = int.MinValue;
        for (int i = 0; i < values.Length; i++)
        {
            if (values[i] >= high) high = values[i];
            else if (values[i] >= pair) pair = values[i];
            else return true;
        }
        return false;
    }

    [Prove, NoThrow, NoOverflow]
    static bool FallingSequence(int[] values)
    {
        Prove.Assume(values.Length <= 500000);
        bool expected = Contract.Exists(0, values.Length, j =>
            Contract.Exists(0, j, i => values[i] > values[j]) &&
            Contract.Exists(j + 1, values.Length, k => values[j] > values[k]));
        return Falling(values) == expected;
    }

    static bool Rising(int[] values)
    {
        int low = int.MaxValue, pair = int.MaxValue;
        for (int i = 0; i < values.Length; i++)
        {
            int x = values[i];
            if (x <= low) low = x;
            else if (x <= pair) pair = x;
            else return true;
        }
        return false;
    }

    [Prove, NoThrow, NoOverflow]
    static bool RisingSequence(int[] values) =>
        Rising(values) == Contract.Exists(0, values.Length, j =>
            Contract.Exists(0, j, i => values[i] < values[j]) &&
            Contract.Exists(j + 1, values.Length, k => values[j] < values[k]));

    static bool ExtendsTie(int[] values)
    {
        int low = int.MaxValue, pair = int.MaxValue;
        for (int i = 0; i < values.Length; i++)
        {
            int x = values[i];
            if (x < low) low = x;
            else if (x <= pair) pair = x;
            else return true;
        }
        return false;
    }

    [ProveFails("returns false")]
    static bool DuplicatePartner(int[] values)
    {
        Prove.Assume(values.Length == 3 && values[0] == 1 && values[1] == 1 && values[2] == 2);
        return ExtendsTie(values) == Contract.Exists(0, values.Length, j =>
            Contract.Exists(0, j, i => values[i] < values[j]) &&
            Contract.Exists(j + 1, values.Length, k => values[j] < values[k]));
    }
}
