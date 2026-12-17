using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;

public static class CollectionChecks
{
    [Prove]
    static bool RoundTrip(int k, int v)
    {
        var d = new Dictionary<int, int> { [k] = v };
        return d.Count == 1 && d.ContainsKey(k) && d[k] == v;
    }

    [Prove]
    static bool Unique(long x, long y)
    {
        var s = new HashSet<long>();
        bool first = s.Add(x);
        bool second = s.Add(y);
        return first && second == (x != y) && s.Count == (x == y ? 1 : 2) && s.Contains(x) && s.Contains(y);
    }

    [Prove]
    static bool Lookup(int k, int other)
    {
        var d = new Dictionary<int, int>();
        d.Add(k, -1);
        bool found = d.TryGetValue(other, out int v);
        return found == (k == other) && v == (found ? -1 : 0);
    }

    [Prove]
    static bool TryAdd(byte k, long x, long y)
    {
        var d = new Dictionary<byte, long>();
        return d.TryAdd(k, x) && !d.TryAdd(k, y) && d[k] == x;
    }

    // A successful insertion cannot wrap Count. Use long for the expected
    // count so a wrapped result cannot agree with a wrapped expectation.
    [Prove]
    static bool DictionaryCount([DefaultComparer] Dictionary<int, int> d, int k, int value)
    {
        Prove.Assume(d != null);
        long before = d.Count;
        bool present = d.ContainsKey(k);
        d[k] = value;
        return d.Count == before + (present ? 0 : 1) && d[k] == value;
    }

    [Prove]
    static bool TryAddCount([DefaultComparer] Dictionary<int, int> d, int k, int value)
    {
        Prove.Assume(d != null);
        long before = d.Count;
        bool present = d.TryGetValue(k, out int old);
        bool added = d.TryAdd(k, value);
        return added != present && d.Count == before + (added ? 1 : 0) && d[k] == (added ? value : old);
    }

    // Test the symbolic boundary without allocating a maximum-size table.
    // A bound on the input instead of the result would hide this case.
    [ProveFails("returns false")]
    static bool ReplacementNeedsSpace([DefaultComparer] Dictionary<int, int> d)
    {
        Prove.Assume(d != null && d.ContainsKey(0));
        d[0] = 1;
        return d.Count < int.MaxValue;
    }

    [Prove, NoAlloc]
    static bool RemoveValue([DefaultComparer] Dictionary<int, int> d, int k)
    {
        Prove.Assume(d != null);
        bool found = d.TryGetValue(k, out int old);
        bool removed = d.Remove(k, out int value);
        return removed == found && value == old && !d.ContainsKey(k);
    }

    [Prove]
    static bool Branch(bool insert, int k)
    {
        var d = new Dictionary<int, int>();
        if (insert) d[k] = 0;
        return d.TryGetValue(k, out var v) == insert && v == 0 && d.Count == (insert ? 1 : 0);
    }

    static void Put(Dictionary<int, int> d, int k) => d[k] = 7;

    [Prove]
    static bool Mutate(int k)
    {
        var d = new Dictionary<int, int>();
        var alias = d;
        Put(d, k);
        bool removed = alias.Remove(k, out int value);
        return removed && value == 7 && !d.ContainsKey(k) && d.Count == 0;
    }

    [Prove]
    static bool Input([DefaultComparer] Dictionary<int, int> d, int k, int v)
    {
        Prove.Assume(d != null);
        if (d.ContainsKey(k)) return d.TryGetValue(k, out int old) && old == d[k];
        d.Add(k, v);
        return d[k] == v;
    }

    [Prove]
    static bool ClearSet([DefaultComparer] HashSet<int> s, int k)
    {
        Prove.Assume(s != null);
        s.Clear();
        return s.Count == 0 && !s.Contains(k) && !s.Remove(k);
    }

    [ProveFails("returns false")]
    static bool Aliased([DefaultComparer] HashSet<int> a, [DefaultComparer] HashSet<int> b, int k)
    {
        Prove.Assume(a != null && b != null && a.Count == 0);
        b.Add(k);
        return !a.Contains(k);
    }

    [Prove]
    static bool StringKey(string x, string y)
    {
        Prove.Assume(x != null && y != null);
        var d = new Dictionary<string, int> { [x] = 1, [y] = 2 };
        return d[x] == (x == y ? 2 : 1);
    }

    [Prove]
    static bool NullElement()
    {
        var s = new HashSet<string> { null };
        return s.Contains(null) && !s.Add(null);
    }

    [Prove]
    static bool StringValue(int k, string s)
    {
        var d = new Dictionary<int, string> { [k] = s };
        return d.ContainsKey(k) && d[k] == s;
    }

    [Prove]
    static bool NullableSet([DefaultComparer] HashSet<int> s, int k)
        => s == null || !s.Contains(k) || s.Count > 0;

    [ProveFails("negative collection capacity")]
    static int NegativeCapacity(int n) => new HashSet<int>(n).Count;

    [ProveFails("null dictionary key")]
    static void NullKey(string k) => new Dictionary<string, int>().ContainsKey(k);

    [ProveFails("duplicate dictionary key")]
    static void Duplicate(int k, int other)
    {
        var d = new Dictionary<int, int>();
        d.Add(k, 1);
        d.Add(other, 2);
    }

    [ProveFails("missing key")]
    static int Missing(int key) => new Dictionary<int, int>()[key];

    [ProveFails("skipped: a mutable collection input needs")]
    static bool UnknownComparer(HashSet<int> s) => s.Contains(1);

    [ProveFails("skipped: a collection constructor with a comparer")]
    static bool ExplicitComparer() => new HashSet<int>((IEqualityComparer<int>)null).Contains(0);

    [ProveFails("skipped: collection key of type")]
    static bool FloatKeys() => new HashSet<double>().Contains(0);

    [Prove]
    static bool Kept(int k, int other, uint value)
    {
        var d = new Dictionary<int, uint> { [k] = value };
        d.Remove(other);
        return k == other ? d.Count == 0 : d[k] == value;
    }

    [Prove]
    static bool Replace(bool select, int k, int x, int y)
    {
        var d = new Dictionary<int, int> { [k] = x };
        if (select) d[k] = y;
        return d.Count == 1 && d[k] == (select ? y : x);
    }

    [ProveFails("writes outside Prove.Modifies")]
    static void UnexpectedWrite([DefaultComparer] Dictionary<int, int> d, int[] a)
    {
        Contract.Requires(a != null && d != null);
        Prove.Modifies(a, 0, a.Length);
        d[0] = 1;
    }

    // Both calls keep Count unchanged. Only the setter changes the entry.
    [ProveFails("writes outside Prove.Modifies")]
    static void OverwriteOutsideFrame([DefaultComparer] Dictionary<int, int> d, int[] a)
    {
        Contract.Requires(a != null && d != null && a.Length == 0 && d.Count == 1 && d.ContainsKey(0));
        Prove.Modifies(a, 0, a.Length);
        d[0] = d[0] + 1;
    }

    [Prove]
    static bool RejectedInsertPreservesFrame([DefaultComparer] Dictionary<int, int> d, int[] a)
    {
        Contract.Requires(a != null && d != null && d.ContainsKey(0));
        Prove.Modifies(a, 0, a.Length);
        int old = d[0];
        return !d.TryAdd(0, old + 1) && d[0] == old;
    }

    [Prove]
    static void FreshAllowed(int[] a)
    {
        Contract.Requires(a != null);
        Prove.Modifies(a, 0, a.Length);
        var s = new HashSet<int>();
        s.Add(1);
        s.Clear();
    }

    [Prove]
    static void NoWrite([DefaultComparer] HashSet<int> s, int[] a, int k)
    {
        Contract.Requires(a != null && s != null && !s.Contains(k));
        Prove.Modifies(a, 0, a.Length);
        s.Remove(k);
    }

    [Prove]
    static bool ByteKeys([DefaultComparer] Dictionary<byte, int> d, byte k)
    {
        Prove.Assume(d != null);
        d[k] = 42;
        return d.Count <= 256;
    }

    [Prove]
    static bool BoolKeys([DefaultComparer] HashSet<bool> s)
    {
        Prove.Assume(s != null);
        return s.Count == (s.Contains(true) ? 1 : 0) + (s.Contains(false) ? 1 : 0);
    }

    // A bound must admit a full table as well as exclude impossible counts.
    [ProveFails("returns false")]
    static bool BooleanTableNeverFull([DefaultComparer] Dictionary<bool, int> d)
    {
        Prove.Assume(d != null);
        return d.Count < 2;
    }

    [Prove]
    static bool TwoMissingBytes([DefaultComparer] HashSet<byte> s, byte a, byte b)
    {
        Prove.Assume(s != null && a != b);
        return s.Contains(a) || s.Contains(b) || s.Count <= 254;
    }

    // Two expressions for the same absent key remove just one possibility.
    [ProveFails("returns false")]
    static bool SameMissingByte([DefaultComparer] HashSet<byte> s, byte a, byte b)
    {
        Prove.Assume(s != null && a == b && a == 0);
        return s.Contains(a) || s.Contains(b) || s.Count < 255;
    }

    [ProveFails("returns false")]
    static bool NoOtherStringKey([DefaultComparer] Dictionary<string, int> d)
    {
        Prove.Assume(d != null);
        return d.ContainsKey("a") || d.ContainsKey("b") || d.Count != 1;
    }

    [Prove]
    static bool BranchKeys(bool left, string x, string y)
    {
        Prove.Assume(x != null && y != null);
        var d = new Dictionary<string, int>();
        if (left) d[x] = 1;
        else d[y] = 2;

        bool same = x == y;
        if (d.Count != 1 || d.ContainsKey(x) != (left || same) || d.ContainsKey(y) != (!left || same))
            return false;
        if (d[left ? x : y] != (left ? 1 : 2)) return false;
        d[x] = 3;
        return d.Count == (left || same ? 1 : 2) && d[x] == 3 && (left || d[y] == (same ? 3 : 2));
    }

    // Equals accepts a NaN round trip. The sign check distinguishes the two zeros.
    [Prove]
    static bool HalfValue(int k, Half x)
    {
        var d = new Dictionary<int, Half> { [k] = x };
        var y = d[k];
        return x.Equals(y) && Half.IsNegative(x) == Half.IsNegative(y);
    }

    [Prove]
    static bool SingleValue(int k, float x)
    {
        var d = new Dictionary<int, float> { [k] = x };
        var y = d[k];
        return x.Equals(y) && float.IsNegative(x) == float.IsNegative(y);
    }

    [Prove]
    static bool DoubleValue(int k, double x)
    {
        var d = new Dictionary<int, double> { [k] = x };
        var y = d[k];
        return x.Equals(y) && double.IsNegative(x) == double.IsNegative(y);
    }
}
