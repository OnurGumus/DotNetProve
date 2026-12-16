using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;

static class Specs
{
    [Prove]
    static bool Holds(int n) => n + 1 != n;

    [Prove]
    static bool SignedZero(double d) => d != 0 || 1 / d > 0;

    [ProveFails("returns false")]
    static bool Rounding(float f, Half h, decimal d)
        => f != 16777216f || h != Half.MaxValue || d != -0.25m || f + 1 > f;

    [ProveFails("overflows")]
    static int ConvertNaN(float f)
    {
        Prove.Assume(float.IsNaN(f));
        return checked((int)f);
    }

    // The division throws before the false return can execute.
    [ProveFails("divides by zero")]
    static bool EarlierFailure(int x)
    {
        Prove.Assume(x == 0);
        _ = 1 / x;
        return false;
    }

    [ProveFails("returns false")]
    static bool Shared(int[] a, int[] b)
    {
        Prove.Assume(a != null && b != null && a.Length == 1 && b.Length == 1 && a[0] == -1);
        b[0] = 0;
        return a[0] == -1;
    }

    [ProveFails("returns false")]
    static bool Text(string s) => s != "a\0\u03bb";

    // The last two code units form one supplementary character. Moving it
    // one position later leaves only half of the pair in the preview.
    [ProveFails("returns false")]
    static bool FullText(string s) => s != "12345678901234\U0001F600";

    [ProveFails("returns false")]
    static bool PartialText(string s) => s != "123456789012345\U0001F600";

    [ProveFails("of null")]
    static int Null(string s) => s.Length;

    [ProveFails("returns false")]
    static bool Prefix(byte[] a) => a == null || a.Length != 17;

    // The invariant forgets the relation between the counter and the
    // result. The model can choose an unreachable result on loop exit.
    [ProveFails("returns false")]
    static bool Induction()
    {
        int total = 0;
        for (int i = 0; i < 2; i++)
        {
            Prove.Invariant(i >= 0 && i <= 2);
            Prove.Decreases(2L - i);
            total++;
        }
        return total == 2;
    }

    [ProveFails("missing key")]
    static int MissingKey(int k) => new Dictionary<int, int>()[k];

    [ProveFails("duplicate dictionary key")]
    static void DuplicateKey(int k)
    {
        var d = new Dictionary<int, int> { [k] = 0 };
        d.Add(k, 1);
    }

    [ProveFails("returns false")]
    static bool Requires(int x)
    {
        Contract.Requires(x > 0);
        return x != 1;
    }
}

sealed class PredicateReplay
{
    bool Positive(int amount) => amount > 0;

    [ProveFails("creates a delegate for an instance method of null")]
    static bool MissingReceiver()
    {
        PredicateReplay rule = null;
        return new int[0].All(rule.Positive);
    }

    [ProveFails("calls System.Linq.Enumerable::All on null")]
    static bool AllNullSource() => Enumerable.All((int[])null, x => x > 0);

    [ProveFails("calls System.Linq.Enumerable::Any on null")]
    static bool AnyNullSource() => Enumerable.Any((int[])null);

    [ProveFails("calls System.Linq.Enumerable::All with a null predicate")]
    static bool AllNullPredicate() => new int[0].All(null);

    [ProveFails("calls System.Linq.Enumerable::Any with a null predicate")]
    static bool AnyNullPredicate() => new int[0].Any(null);
}

static class SumReplay
{
    [ProveFails("calls System.Linq.Enumerable::Sum on null")]
    static int SumNullSource() => Enumerable.Sum((int[])null);

    [ProveFails("calls System.Linq.Enumerable::Sum with a null selector")]
    static int SumNullSelector() => new int[0].Sum((Func<int, int>)null);
}

static class FoldReplay
{
    [ProveFails("calls System.Linq.Enumerable::Aggregate on null")]
    static int FoldNullSource() => Enumerable.Aggregate((int[])null, 0, (a, x) => a + x);

    [ProveFails("calls System.Linq.Enumerable::Aggregate with a null accumulator")]
    static int FoldNullFunction() => new int[0].Aggregate(0, (Func<int, int, int>)null);

    [ProveFails("returns false")]
    static bool Overdraft()
    {
        var payments = new int[2];
        payments[0] = 4;
        payments[1] = 7;
        return payments.Aggregate(10, (left, p) => left - p) >= 0;
    }

    [ProveFails("divides by zero")]
    static int IndependentDivision(int length)
    {
        // Isolate the division failure from impossible array lengths.
        Prove.Assume(length >= 0 && length <= int.MaxValue / sizeof(int));
        if (length == 0) return 1 / length;
        // The decimal fold is only reached on the other branch.
        _ = new int[length].Aggregate(0m, (total, _) => total);
        return length;
    }

    [ProveFails("skipped: fold invariant inconclusive")]
    static bool DependsOnDecimalFold(int[] items)
    {
        Prove.Assume(items != null);
        return items.Aggregate(1m, (state, _) => -state) == 1m;
    }
}
