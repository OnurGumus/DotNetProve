using System.Collections.Generic;
using System.Linq;

public static class ListPredicates
{
    [Prove]
    static bool AnyMatchesCount(List<int> xs) => xs == null || xs.GetType() != typeof(List<int>) || xs.Any() == (xs.Count != 0);

    [Prove]
    static bool AddedIsPresent(int x)
    {
        var xs = new List<int> { 1, x };
        return xs.Any(v => v == x) && xs.All(v => v == 1 || v == x);
    }

    [ProveFails("returns false")]
    static bool EmptyListHasItem() => new List<int>().Any();

    [Prove]
    static bool StopsEarly()
    {
        var xs = new List<int> { 1, 0 };
        return xs.Any(x => 1 / x == 1) && !xs.All(x => 1 / x != 1);
    }

    [ProveFails("skipped: a collection predicate that writes memory")]
    static bool ChangesList(List<int> xs)
    {
        Prove.Assume(xs != null && xs.GetType() == typeof(List<int>) && xs.Count > 0);
        return xs.All(x => (xs[0] = x) == x);
    }

    [ProveFails("skipped: Prove.UpTo inside a quantified predicate")]
    static bool CannotHideListItem()
    {
        var xs = new List<int> { 11 };
        return !xs.Any(v => { Prove.UpTo(v, 10); return true; });
    }

    [ProveFails("skipped: a list may share its backing array")]
    static bool SharedPredicate(List<int> xs, int[] a)
    {
        Prove.Assume(xs != null && xs.GetType() == typeof(List<int>) && a != null && a.Length > 0);
        bool before = xs.All(v => v == 1);
        a[0] = 2;
        return !before || xs.All(v => v == 1);
    }
}
