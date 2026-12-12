using System.Collections.Generic;
using System.Linq;

public static class Quantifiers
{
    [Prove]
    static bool Dual(int[] a, int n)
    {
        Prove.Assume(a != null);
        return a.All(x => x >= n) == !a.Any(x => x < n);
    }

    [Prove]
    static bool EmptyNumbers() => new int[0].All(x => x > 0) && !new int[0].Any(x => x > 0);

    [ProveFails("returns false")]
    static bool NotAllPositive() => new[] { 1, 0 }.All(x => x > 0);
}

public static class GuardedPredicates
{
    [ProveFails("enumerates a null collection")]
    static bool MissingArray() => Enumerable.All((int[])null, x => x > 0);

    [ProveFails("skipped: a collection predicate that writes memory")]
    static bool Impure(int[] a)
    {
        Prove.Assume(a != null && a.Length > 0);
        return a.All(x => (a[0] = x) == x);
    }

    [Prove]
    static bool AnyMatchesCount(List<int> xs) => xs == null || xs.Any() == (xs.Count != 0);

    [Prove]
    static bool AddedIsPresent(int x)
    {
        var xs = new List<int> { 1, x };
        return xs.Any(v => v == x) && xs.All(v => v == 1 || v == x);
    }

    [ProveFails("returns false")]
    static bool EmptyListHasItem() => new List<int>().Any();
}
