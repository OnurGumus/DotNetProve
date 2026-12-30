using System;
using System.Collections.Generic;
using System.Linq;

static class WideLevels
{
    static bool Less(long total, long best) => total < best;

    static int FirstMinimum(BranchNode root)
    {
        var q = new Queue<BranchNode>();
        q.Enqueue(root);
        long score = long.MaxValue;
        int winner = 0, depth = 0;
        while (q.Count > 0)
        {
            ++depth;
            long cost = 0;
            for (int n = q.Count; n > 0; --n)
            {
                var item = q.Dequeue();
                cost += item.Key;
                if (item.A != null) q.Enqueue(item.A);
                if (item.B != null) q.Enqueue(item.B);
            }
            if (Less(cost, score))
            {
                score = cost;
                winner = depth;
            }
        }
        return winner;
    }

    [Prove, NoThrow, NoOverflow]
    static bool FirstWideMinimum(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        var rows = Prove.TreeLevels(p, nameof(BranchNode.Key));
        Prove.Assume(rows.Length > 0);
        Prove.Assume(rows.Sum(r => (long)r.Length) <= 400);
        Prove.Assume(rows.Min(r => r.Min()) >= -7);
        Prove.Assume(rows.Max(r => r.Max()) <= 12);
        var costs = rows.Select(r => r.Sum()).ToArray();
        return FirstMinimum(p!) == Array.IndexOf(costs, costs.Min()) + 1;
    }

    static bool LessOrEqual(long total, long best) => total <= best;

    static int LastMinimum(BranchNode root)
    {
        var q = new Queue<BranchNode>();
        q.Enqueue(root);
        long score = long.MaxValue;
        int winner = 0, depth = 0;
        while (q.Count > 0)
        {
            ++depth;
            long cost = 0;
            for (int n = q.Count; n > 0; --n)
            {
                var item = q.Dequeue();
                cost += item.Key;
                if (item.A != null) q.Enqueue(item.A);
                if (item.B != null) q.Enqueue(item.B);
            }
            if (LessOrEqual(cost, score))
            {
                score = cost;
                winner = depth;
            }
        }
        return winner;
    }

    [ProveFails("wrong level index")]
    static bool LastTieIsWrong(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        var rows = Prove.TreeLevels(p, nameof(BranchNode.Key));
        Prove.Assume(rows.Length > 0);
        Prove.Assume(rows.Sum(r => (long)r.Length) <= 400);
        Prove.Assume(rows.Min(r => r.Min()) >= -7);
        Prove.Assume(rows.Max(r => r.Max()) <= 12);
        var costs = rows.Select(r => r.Sum()).ToArray();
        return LastMinimum(p!) == Array.IndexOf(costs, costs.Min()) + 1;
    }

    [ProveFails("skipped: tree level total can exceed Int32")]
    static bool WideAccumulatorStillNeedsBoundedReference(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        var rows = Prove.TreeLevels(p, nameof(BranchNode.Key));
        Prove.Assume(rows.Length > 0);
        Prove.Assume(rows.Sum(r => (long)r.Length) <= 400);
        Prove.Assume(rows.Min(r => r.Min()) >= -7);
        Prove.Assume(rows.Max(r => r.Max()) <= int.MaxValue);
        var costs = rows.Select(r => r.Sum()).ToArray();
        return FirstMinimum(p!) == Array.IndexOf(costs, costs.Min()) + 1;
    }
}
