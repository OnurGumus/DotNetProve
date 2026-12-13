using System;
using System.Collections.Generic;
using System.Linq;

public static class ListFolds
{
    [Prove]
    static bool ListPayments(int balance, List<int> payments)
    {
        Prove.Assume(balance >= 0 && payments != null && payments.GetType() == typeof(List<int>));
        return payments.Aggregate(balance, (left, p) => p > 0 && p <= left ? left - p : left) >= 0;
    }

    [Prove]
    static bool ListCredits(List<int> xs)
    {
        Prove.Assume(xs != null && xs.GetType() == typeof(List<int>) && xs.All(x => x >= 0));
        return xs.Aggregate(0L, (total, x) => checked(total + x)) >= 0;
    }

    [Prove]
    static bool ListLimit(int limit, List<int> xs)
    {
        Prove.Assume(xs != null && xs.GetType() == typeof(List<int>));
        return xs.Aggregate(0, (n, x) => x > limit ? checked(n + 1) : n) <= xs.Count;
    }

    [Prove]
    static bool ListOrder()
    {
        var digits = new List<int> { 2, 3 };
        digits.Insert(0, 1);
        digits[2] = 4;
        return digits.Aggregate(0, (n, x) => n * 10 + x) == 124;
    }

    [Prove]
    static bool ListCount(List<int> xs)
    {
        Prove.Assume(xs != null && xs.GetType() == typeof(List<int>));
        return xs.Aggregate(0, (n, _) => checked(n + 1)) == xs.Count;
    }

    [Prove]
    static bool ListEmptySeed(List<int> xs, int seed)
    {
        Prove.Assume(xs != null && xs.GetType() == typeof(List<int>) && xs.Count == 0);
        return xs.Aggregate(seed, (n, x) => n / x) == seed;
    }

    [Prove]
    static bool ListValidated(List<int> xs)
    {
        Prove.Assume(xs != null && xs.GetType() == typeof(List<int>) && xs.All(x => x >= 0));
        return xs.Aggregate(true, (valid, x) => valid && x >= 0);
    }

    [ProveFails("returns false")]
    static bool ListOverdraft() => new List<int> { 4, 7 }.Aggregate(10, (left, p) => left - p) >= 0;

    [ProveFails("overflows (checked arithmetic)")]
    static int ListOverflow() => new List<int> { 0, 1 }.Aggregate(int.MaxValue, (n, x) => checked(n + x));

    [ProveFails("calls System.Linq.Enumerable::Aggregate on null")]
    static int ListMissingSource() => Enumerable.Aggregate((List<int>)null, 0, (n, x) => n + x);

    [ProveFails("with a null accumulator")]
    static int ListNullFolder() => new List<int>().Aggregate(0, (Func<int, int, int>)null);

    [ProveFails("skipped: fold requires a read-only accumulator function")]
    static int ListChangesDuringFold()
    {
        var xs = new List<int> { 1 };
        // A folder must leave the source untouched even when Count stays the same.
        return xs.Aggregate(0, (n, x) => { xs[0] = x + 1; return n + x; });
    }

    [ProveFails("skipped: a list may share its backing array")]
    static bool ListFoldSharedStorage(List<int> xs, int[] data)
    {
        Prove.Assume(xs != null && xs.GetType() == typeof(List<int>) && data != null && data.Length > 0);
        data[0] = 0;
        return xs.Aggregate(0, (n, _) => n + 1) == xs.Count;
    }

    // A subclass may reimplement IEnumerable<int> independently of Count.
    [ProveFails("skipped: LINQ requires an exact List<T>")]
    static bool UncheckedListCount(List<int> xs)
    {
        Prove.Assume(xs != null);
        return xs.Aggregate(0, (n, _) => n + 1) == xs.Count;
    }

    [ProveFails("skipped: LINQ requires an exact List<T>")]
    static bool UncheckedListPredicate(List<int> xs)
    {
        Prove.Assume(xs != null && xs.Count == 0);
        return xs.All(x => x > 0);
    }

    [Prove]
    static bool GuardedListCount(List<int> xs)
    {
        if (xs == null || xs.GetType() != typeof(List<int>)) return true;
        return xs.Aggregate(0, (n, _) => n + 1) == xs.Count;
    }

    [ProveFails("skipped: LINQ requires an exact List<T>")]
    static bool DerivedListCount(List<int> xs)
    {
        if (xs == null || xs.GetType() == typeof(List<int>)) return true;
        return xs.Aggregate(0, (n, _) => n + 1) == xs.Count;
    }
}
