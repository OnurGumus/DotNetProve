using System.Collections.Generic;
using System.Collections.Immutable;
using static System.Diagnostics.Contracts.Contract;

static class Tables
{
    [Prove] static bool Sets([DefaultComparer] ImmutableDictionary<int, int> d, int k, int j)
    {
        var e = d.SetItem(k, 7);
        return e[k] == 7 && e.ContainsKey(k) && (j == k || e.ContainsKey(j) == d.ContainsKey(j)) && e.Count == d.Count + (d.ContainsKey(k) ? 0 : 1);
    }

    [Prove] static bool KeepsOld([DefaultComparer] ImmutableDictionary<int, int> d, int k)
    {
        Requires(d.ContainsKey(k));
        int n = d.Count, v = d[k];
        d.SetItem(k, v + 1).Remove(k).Clear();
        return d.Count == n && d[k] == v;
    }

    [ProveFails("returns false")] static bool ChangesOld([DefaultComparer] ImmutableDictionary<int, int> d, int k)
    {
        d.SetItem(k, 7);
        return d.ContainsKey(k);
    }

    [ProveFails("skipped: an immutable collection input needs [DefaultComparer]")] static bool AnyComparer(ImmutableDictionary<int, int> d, int k) => d.SetItem(k, 7)[k] == 7;
    [ProveFails("skipped: an immutable collection input needs [DefaultComparer]")] static bool AnySetComparer(ImmutableHashSet<int> s, int k) => s.Add(k).Contains(k);
    [ProveFails("looks up a missing key")] static int Missing([DefaultComparer] ImmutableDictionary<int, int> d, int k) => d[k];
    [ProveFails("adds a key that has another value")] static int AddsTwice([DefaultComparer] ImmutableDictionary<int, int> d, int k) => d.Add(k, 1).Count;

    // Unlike Dictionary<TKey, TValue>, adding the same pair again is allowed.
    [Prove] static bool AddsSamePair([DefaultComparer] ImmutableDictionary<int, int> d, int k)
    {
        Requires(!d.ContainsKey(k));
        return d.Add(k, 1).Add(k, 1).Count == d.Count + 1;
    }

    [ProveFails("adds a key that has another value")] static void AddsOtherPair([DefaultComparer] ImmutableDictionary<int, int> d, int k)
    {
        Requires(!d.ContainsKey(k));
        d.Add(k, 1).Add(k, 2);
    }

    [Prove] static bool Tries([DefaultComparer] ImmutableDictionary<int, int> d, int k)
    {
        bool found = d.TryGetValue(k, out int v);
        return found == d.ContainsKey(k) && v == (found ? d[k] : 0) && v == d.GetValueOrDefault(k);
    }

    [ProveFails("returns false")] static bool TriesWrong([DefaultComparer] ImmutableDictionary<int, int> d, int k) => d.TryGetValue(k, out int v) || v != 0;
    [Prove] static bool Fallback([DefaultComparer] ImmutableDictionary<int, int> d, int k) => d.ContainsKey(k) || d.GetValueOrDefault(k, 5) == 5;
    [Prove] static bool Removes([DefaultComparer] ImmutableDictionary<int, int> d, int k) => !d.Remove(k).ContainsKey(k);
    [ProveFails("returns false")] static bool RemovesOne([DefaultComparer] ImmutableDictionary<int, int> d, int k) => d.Remove(k).Count == d.Count - 1;

    [Prove] static bool Words([DefaultComparer] ImmutableDictionary<string, int> d, string k)
    {
        var e = d.SetItem(k, 3);
        return e[k] == 3 && e.Count >= d.Count;
    }

    [ProveFails("uses a null dictionary key")] static void NullKey([DefaultComparer] ImmutableDictionary<string, int> d, string? k) => d.ContainsKey(k!);

    [Prove] static bool Builds(int k)
    {
        var d = ImmutableDictionary<int, bool>.Empty.Add(k, true);
        return d.Count == 1 && d[k] && ImmutableDictionary.Create<int, int>().IsEmpty;
    }

    [Prove] static bool Members([DefaultComparer] ImmutableHashSet<int> s, int x, int y)
    {
        var t = s.Add(x);
        return t.Contains(x) && t.Count == s.Count + (s.Contains(x) ? 0 : 1) && (x == y || t.Contains(y) == s.Contains(y)) && !t.Remove(x).Contains(x);
    }

    [ProveFails("returns false")] static bool AlwaysGrows([DefaultComparer] ImmutableHashSet<int> s, int x) => s.Add(x).Count == s.Count + 1;

    [Prove] static bool Algebra([DefaultComparer] ImmutableHashSet<int> a, [DefaultComparer] ImmutableHashSet<int> b, int x)
    {
        Requires(a.Count < 100 && b.Count < 100);
        return a.Union(b).Contains(x) == (a.Contains(x) || b.Contains(x)) && a.Intersect(b).Contains(x) == (a.Contains(x) && b.Contains(x))
            && a.Except(b).Contains(x) == (a.Contains(x) && !b.Contains(x)) && a.Intersect(b).IsSubsetOf(a) && a.Union(b).Count <= a.Count + b.Count;
    }

    [ProveFails("returns false")] static bool UnionAdds([DefaultComparer] ImmutableHashSet<int> a, [DefaultComparer] ImmutableHashSet<int> b)
    {
        Requires(a.Count < 100 && b.Count < 100);
        return a.Union(b).Count == a.Count + b.Count;
    }

    [Prove] static bool SameSets(int x, int y) => ImmutableHashSet.Create(x).Add(y).SetEquals(ImmutableHashSet.Create(y).Add(x));
    [ProveFails("returns false")] static bool TwoMembers(int x, int y) => ImmutableHashSet.Create(x).Add(y).Count == 2;

    [Prove] static bool Branches([DefaultComparer] ImmutableDictionary<int, int> d, bool more, int k)
    {
        var e = more ? d.SetItem(k, 1) : d.Remove(k);
        return e.ContainsKey(k) == more;
    }
}
