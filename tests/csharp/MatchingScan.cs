#nullable enable
using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;

static class MatchingChecks
{
    // XOR is another way to give every value one partner. With a zero
    // mask every value is its own partner, including negative values.
    static int Gain(int[] values, int mask, int i)
    {
        int x = values[i], y = mask ^ x;
        int a = values.AsSpan(0, i).Count(x);
        if (x == y) return a & 1;
        int b = values.AsSpan(0, i).Count(y);
        return Math.Min(a + 1, b) - Math.Min(a, b);
    }

    static int[] Prefixes(int[] values, int mask)
    {
        var totals = new int[values.Length + 1];
        for (int i = 0; i < values.Length; i++)
        {
            Prove.Invariant(totals[0] == 0 && 0 <= totals[i] && totals[i] <= i);
            Prove.Invariant(Contract.ForAll(0, i, j =>
                totals[j + 1] == (long)totals[j] + Gain(values, mask, j)));
            totals[i + 1] = totals[i] + Gain(values, mask, i);
        }
        return totals;
    }

    static int Match(int[] values, int mask, int cost)
    {
        var left = new Dictionary<int, int>();
        int count = 0;
        for (int i = 0; i < values.Length; i++)
        {
            int x = values[i], y = mask ^ x;
            if (left.TryGetValue(y, out int waiting) && waiting > 0)
            {
                left[y] = waiting - cost;
                count++;
            }
            else
            {
                left.TryGetValue(x, out int old);
                left[x] = old + 1;
            }
        }
        return count;
    }

    [Prove, NoThrow, NoOverflow]
    static bool DisjointXor(int[] values, int mask)
    {
        Prove.Assume(values.Length <= 100000);
        Prove.Modifies(values, 0, 0);
        int[] totals = Prefixes(values, mask);
        return Match(values, mask, 1) == totals[values.Length];
    }

    [ProveFails("returns false")]
    static bool ReusedPartner(int[] values)
    {
        Prove.Assume(values.Length == 3 && values[0] == 2 && values[1] == 3 && values[2] == 3);
        int[] totals = Prefixes(values, 1);
        return Match(values, 1, 0) == totals[values.Length];
    }

    static int WriteAndCount(int[] values, int i)
    {
        values[i] = 0;
        return values.AsSpan(0, i).Count(0);
    }

    [ProveFails("skipped: lambda writes memory")]
    static bool RejectWritingCounter(int[] values) =>
        Contract.ForAll(0, values.Length, i => WriteAndCount(values, i) <= i);
}
