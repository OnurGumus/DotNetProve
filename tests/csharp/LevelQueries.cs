#nullable enable
using System;
using System.Collections.Generic;
using System.Linq;

static class LevelQueries
{
    static IList<int> LeadingKeys(BranchNode? root)
    {
        var result = new List<int>();
        var pending = new Queue<BranchNode>();
        if (root != null) pending.Enqueue(root);
        while (pending.Count > 0)
        {
            int size = pending.Count;
            for (int k = 0; k < size; k++)
            {
                var item = pending.Dequeue();
                if (k == 0) result.Add(item.Key);
                if (item.A != null) pending.Enqueue(item.A);
                if (item.B != null) pending.Enqueue(item.B);
            }
        }
        return result;
    }

    [Prove, NoThrow, NoOverflow]
    static bool FirstPerRow(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        var rows = Prove.TreeLevels(p, nameof(BranchNode.Key));
        Prove.Assume(rows.Sum(r => (long)r.Length) <= 400);
        return LeadingKeys(p).SequenceEqual(rows.Select(r => r.First()));
    }

    [ProveFails("wrong level values")]
    static bool ReversedFieldOrder(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.B), nameof(BranchNode.A)));
        var rows = Prove.TreeLevels(p, nameof(BranchNode.Key));
        Prove.Assume(rows.Sum(r => (long)r.Length) <= 400);
        return LeadingKeys(p).SequenceEqual(rows.Select(r => r.First()));
    }

    static int Cheapest(BranchNode root)
    {
        var q = new Queue<BranchNode>();
        q.Enqueue(root);
        int score = int.MaxValue, winner = 0, depth = 0;
        while (q.Count > 0)
        {
            ++depth;
            int cost = 0;
            for (int n = q.Count; n > 0; --n)
            {
                var item = q.Dequeue();
                cost += item.Key;
                if (item.A != null) q.Enqueue(item.A);
                if (item.B != null) q.Enqueue(item.B);
            }
            if (cost < score)
            {
                score = cost;
                winner = depth;
            }
        }
        return winner;
    }

    [Prove, NoThrow, NoOverflow]
    static bool FirstMinimumRowCost(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        var rows = Prove.TreeLevels(p, nameof(BranchNode.Key));
        Prove.Assume(rows.Length > 0);
        Prove.Assume(rows.Sum(r => (long)r.Length) <= 400);
        Prove.Assume(rows.Min(r => r.Min()) >= -7);
        Prove.Assume(rows.Max(r => r.Max()) <= 12);
        var costs = rows.Select(r => r.Sum()).ToArray();
        return Cheapest(p!) == Array.IndexOf(costs, costs.Min()) + 1;
    }

    [ProveFails("skipped: tree level total can exceed Int32")]
    static bool UnboundedCosts(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        var rows = Prove.TreeLevels(p, nameof(BranchNode.Key));
        Prove.Assume(rows.Length > 0);
        Prove.Assume(rows.Sum(r => (long)r.Length) <= 400);
        Prove.Assume(rows.Min(r => r.Min()) >= -7);
        Prove.Assume(rows.Max(r => r.Max()) <= int.MaxValue);
        var costs = rows.Select(r => r.Sum()).ToArray();
        return Cheapest(p!) == Array.IndexOf(costs, costs.Min()) + 1;
    }
}
