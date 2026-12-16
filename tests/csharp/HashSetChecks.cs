using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;

public static class HashSetChecks
{
    [Prove]
    static bool OnlyEligible([DefaultComparer] HashSet<int> eligible, [DefaultComparer] HashSet<int> applicants)
    {
        Prove.Assume(eligible != null && applicants != null);
        Prove.Assume(eligible.GetType() == typeof(HashSet<int>));
        applicants.IntersectWith(eligible);
        return applicants.IsSubsetOf(eligible);
    }

    [Prove]
    static bool UnionMember([DefaultComparer] HashSet<int> a, [DefaultComparer] HashSet<int> b, int k)
    {
        Prove.Assume(a != null && b != null && b.GetType() == typeof(HashSet<int>));
        bool expected = a.Contains(k) || b.Contains(k);
        a.UnionWith(b);
        return a.Contains(k) == expected && a.IsSupersetOf(b);
    }

    [Prove]
    static bool UnionCount([DefaultComparer] HashSet<int> a, [DefaultComparer] HashSet<int> b)
    {
        Prove.Assume(a != null && b != null && b.GetType() == typeof(HashSet<int>));
        int before = a.Count;
        a.UnionWith(b);
        return a.Count >= 0 && a.Count >= before;
    }

    [Prove]
    static bool ToggleCount([DefaultComparer] HashSet<int> a, [DefaultComparer] HashSet<int> b)
    {
        Prove.Assume(a != null && b != null && b.GetType() == typeof(HashSet<int>));
        a.SymmetricExceptWith(b);
        return a.Count >= 0;
    }

    // SetEquals uses the size of the symmetric difference. That
    // intermediate can exceed Int32.MaxValue without allocating a set.
    [ProveFails("returns false")]
    static bool WideComparison([DefaultComparer] HashSet<int> a, [DefaultComparer] HashSet<int> b)
    {
        Prove.Assume(a != null && b != null && a != b && b.GetType() == typeof(HashSet<int>));
        Prove.Assume(a.Count == 1_100_000_000 && b.Count == 1_100_000_000 && !a.Overlaps(b));
        return a.SetEquals(b);
    }

    [Prove]
    static bool ExceptMember([DefaultComparer] HashSet<long> a, [DefaultComparer] HashSet<long> b, long k)
    {
        Prove.Assume(a != null && b != null && b.GetType() == typeof(HashSet<long>));
        bool expected = a.Contains(k) && !b.Contains(k);
        var alias = a;
        a.ExceptWith(b);
        return alias.Contains(k) == expected && !alias.Overlaps(b);
    }

    [Prove]
    static bool ToggleMember([DefaultComparer] HashSet<byte> a, [DefaultComparer] HashSet<byte> b, byte k)
    {
        Prove.Assume(a != null && b != null && b.GetType() == typeof(HashSet<byte>));
        bool expected = a.Contains(k) != b.Contains(k);
        a.SymmetricExceptWith(b);
        return a.Contains(k) == expected;
    }

    [Prove]
    static bool Relations([DefaultComparer] HashSet<int> a, [DefaultComparer] HashSet<int> b)
    {
        Prove.Assume(a != null && b != null);
        Prove.Assume(a.GetType() == typeof(HashSet<int>) && b.GetType() == typeof(HashSet<int>));
        return a.IsProperSubsetOf(b) == (a.IsSubsetOf(b) && !a.SetEquals(b))
            && a.IsProperSubsetOf(b) == b.IsProperSupersetOf(a)
            && a.SetEquals(b) == (a.IsSubsetOf(b) && b.IsSubsetOf(a))
            && a.Overlaps(b) == b.Overlaps(a);
    }

    [Prove]
    static bool OwnOperand([DefaultComparer] HashSet<int> a)
    {
        Prove.Assume(a != null && a.GetType() == typeof(HashSet<int>));
        var snapshot = new HashSet<int>(a);
        a.UnionWith(a);
        a.IntersectWith(a);
        if (!a.SetEquals(snapshot)) return false;
        a.ExceptWith(a);
        snapshot.SymmetricExceptWith(snapshot);
        return a.Count == 0 && snapshot.Count == 0;
    }

    [Prove]
    static bool CopiesDoNotAlias([DefaultComparer] HashSet<int> a, int x)
    {
        Prove.Assume(a != null && a.GetType() == typeof(HashSet<int>));
        var copy = new HashSet<int>(a);
        copy.SymmetricExceptWith(new HashSet<int>{x});
        return copy != a && !copy.SetEquals(a) && copy.Contains(x) != a.Contains(x);
    }

    [Prove]
    static bool DuplicateInput(int x, int y)
    {
        var a = new HashSet<int>(new[] {x, y, x});
        a.SymmetricExceptWith(new[] {x, x});
        return a.Count == (x == y ? 0 : 1) && !a.Contains(x) && a.Contains(y) == (x != y);
    }

    [Prove]
    static bool ListInput(int x, int y)
    {
        var a = new HashSet<int>();
        a.UnionWith(new List<int>{ x, x, y });
        return a.SetEquals(new[] {x, y});
    }

    [Prove]
    static bool JoinedSet([DefaultComparer] HashSet<int> a, bool add, int k)
    {
        Prove.Assume(a != null);
        var one = new HashSet<int>{k};
        if (add) a.UnionWith(one);
        else a.ExceptWith(one);
        return a.Contains(k) == add && a.Overlaps(one) == add;
    }

    [Prove]
    static bool StringKeys(string x, string y)
    {
        var a = new HashSet<string>{x, null};
        var b = new HashSet<string>{y, null};
        a.ExceptWith(b);
        return a.Count == (x == null || x == y ? 0 : 1);
    }

    [ProveFails("returns false")]
    static bool WrongUnion()
    {
        var eligible = new HashSet<int>{1, 2};
        var applicants = new HashSet<int>{2, 3};
        applicants.UnionWith(eligible);
        return applicants.IsSubsetOf(eligible);
    }

    [ProveFails("returns false")]
    static bool WrongToggle()
    {
        var a = new HashSet<int>{1};
        a.SymmetricExceptWith(new HashSet<int>{1, 2});
        return a.Contains(1);
    }

    [ProveFails("passes null to a HashSet operation")]
    static bool NullSource() => new HashSet<int>().Overlaps(null);

    [ProveFails("calls UnionWith of null")]
    static void NullReceiver() => ((HashSet<int>)null).UnionWith(new HashSet<int>());

    [ProveFails("skipped: HashSet algebra requires an exact HashSet<T> source")]
    static bool PossibleSubclass([DefaultComparer] HashSet<int> other)
    {
        Prove.Assume(other != null);
        var a = new HashSet<int>();
        a.UnionWith(other);
        return a.SetEquals(other);
    }

    [Prove]
    static bool BoundedArray(int[] ids, int first)
    {
        Prove.Assume(ids != null && ids.Length <= 4);
        var members = new HashSet<int>(ids);
        members.UnionWith(new[] { first });
        return members.Count <= ids.Length + 1 && members.Contains(first)
            && (ids.Length == 0 || members.Contains(ids[0]));
    }

    [ProveFails("skipped: HashSet array or list source needs a proven length")]
    static bool UnboundedArray(int[] ids)
    {
        Prove.Assume(ids != null);
        return new HashSet<int>(ids).Count <= ids.Length;
    }

    [Prove]
    static bool AliasOrSeparate([DefaultComparer] HashSet<int> a, [DefaultComparer] HashSet<int> b, int k)
    {
        Prove.Assume(a != null && b != null);
        bool had = b.Contains(k);
        a.SymmetricExceptWith(new HashSet<int>{k});
        return b.Contains(k) == (a == b ? !had : had);
    }

    [ProveFails("returns false")]
    static bool WrongAlias([DefaultComparer] HashSet<int> a, [DefaultComparer] HashSet<int> b)
    {
        Prove.Assume(a != null && b != null && a.Count == 0);
        b.UnionWith(new HashSet<int>{42});
        return !a.Contains(42);
    }

    [Prove]
    static bool IntersectionKeepsAll([DefaultComparer] HashSet<int> eligible,
        [DefaultComparer] HashSet<int> applicants, int id)
    {
        Prove.Assume(eligible != null && applicants != null && eligible.GetType() == typeof(HashSet<int>));
        bool qualifies = eligible.Contains(id) && applicants.Contains(id);
        applicants.IntersectWith(eligible);
        return applicants.Contains(id) == qualifies;
    }

    [Prove]
    static bool ToggleTwice([DefaultComparer] HashSet<int> a, [DefaultComparer] HashSet<int> b)
    {
        Prove.Assume(a != null && b != null && a != b);
        Prove.Assume(a.GetType() == typeof(HashSet<int>) && b.GetType() == typeof(HashSet<int>));
        var copy = new HashSet<int>(a);
        a.SymmetricExceptWith(b);
        a.SymmetricExceptWith(b);
        return a.SetEquals(copy);
    }

    [Prove]
    static bool EmptyRelations()
    {
        var a = new HashSet<int>();
        var b = new HashSet<int>{1};
        return !a.Overlaps(a) && a.IsSubsetOf(a) && !a.IsProperSubsetOf(a)
            && a.IsProperSubsetOf(b) && b.IsProperSupersetOf(a) && !b.IsSubsetOf(a);
    }

    [Prove]
    static bool NoSetMutation([DefaultComparer] HashSet<int> a, int[] output)
    {
        Contract.Requires(a != null && output != null && a.Contains(1));
        Prove.Modifies(output, 0, output.Length);
        a.UnionWith(new HashSet<int>{1});
        return a.Contains(1);
    }

    [ProveFails("writes outside Prove.Modifies")]
    static void SameCountStillWrites([DefaultComparer] HashSet<int> a, int[] output)
    {
        Contract.Requires(a != null && output != null && output.Length == 0 && a.Count == 1 && a.Contains(1));
        Prove.Modifies(output, 0, output.Length);
        a.SymmetricExceptWith(new HashSet<int>{1, 2});
    }
}
