#nullable enable
using System.Collections.Generic;
using System.Linq;

static class BranchFrequencies
{
    static long Size(BranchNode? t) => t == null ? 0 : Size(t.B) + Size(t.A) + 1;

    // Count ancestor/descendant pairs whose keys sum to the parameter.
    // A virtual ancestor with key zero precedes the root.
    static int Count(IEnumerable<long> ancestors, long key, int sum) =>
        ancestors.Count(earlier => earlier + key == sum);

    static int Pairs(BranchNode? t, int sum, long parent, IEnumerable<long> ancestors)
    {
        if (t == null) return 0;
        long key = t.Key;
        var next = ancestors.Append(key);
        return Count(ancestors, key, sum) + Pairs(t.A, sum, key, next) + Pairs(t.B, sum, key, next);
    }

    static int Read(Dictionary<long, int> seen, long k) =>
        seen.TryGetValue(k, out int n) ? n : 0;

    static int Scan(BranchNode? root, int sum)
    {
        var seen = new Dictionary<long, int> { [0] = 1 };
        int Visit(BranchNode? t, long parent)
        {
            if (t == null) return 0;
            long key = t.Key;
            int total = Read(seen, sum - key);
            seen[key] = Read(seen, key) + 1;
            total += Visit(t.B, key) + Visit(t.A, key);
            seen[key]--;
            return total;
        }
        return Visit(root, 0L);
    }

    [Prove, NoThrow, NoOverflow]
    static bool AncestorPairs(BranchNode? t, int sum)
    {
        Prove.Assume(Prove.IsTree(t, "A", "B"));
        Prove.Assume(Size(t) <= 512);
        return Scan(t, sum) == Pairs(t, sum, 0L, new long[] { 0 });
    }

    static int Leak(BranchNode? root, int sum)
    {
        var seen = new Dictionary<long, int> { [0] = 1 };
        int Visit(BranchNode? t, long parent)
        {
            if (t == null) return 0;
            long key = t.Key;
            int total = Read(seen, sum - key);
            seen[key] = Read(seen, key) + 1;
            return total + Visit(t.A, key) + Visit(t.B, key);
        }
        return Visit(root, 0L);
    }

    [ProveFails("wrong recursive count")]
    static bool SiblingLeak(BranchNode? t, int sum)
    {
        Prove.Assume(Prove.IsTree(t, "A", "B"));
        Prove.Assume(Size(t) <= 512);
        return Leak(t, sum) == Pairs(t, sum, 0L, new long[] { 0 });
    }

    // The short replays never contain this key. Induction must still
    // check the postcondition at every possible dictionary entry.
    static int RareLeak(BranchNode? root, int sum)
    {
        var seen = new Dictionary<long, int> { [0] = 1 };
        int Visit(BranchNode? t, long parent)
        {
            if (t == null) return 0;
            long key = t.Key;
            int total = Read(seen, sum - key);
            seen[key] = Read(seen, key) + 1;
            total += Visit(t.A, key) + Visit(t.B, key);
            seen[key] = seen[key] - 1 + Read(seen, 12345L);
            return total;
        }
        return Visit(root, 0L);
    }

    [ProveFails("skipped: node induction: dictionary not restored")]
    static bool UnbalancedBranch(BranchNode? t, int sum)
    {
        Prove.Assume(Prove.IsTree(t, "A", "B"));
        Prove.Assume(Size(t) <= 512);
        return RareLeak(t, sum) == Pairs(t, sum, 0L, new long[] { 0 });
    }
}
