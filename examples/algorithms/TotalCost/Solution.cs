using Window = System.Collections.Generic.PriorityQueue<int, (int Cost, int Index)>;

/// <summary>LeetCode 2462. Split eligible workers into two disjoint queues and replenish only the winning side.</summary>
public class Solution
{
    /// <summary>An empty unseen interval cannot supply another candidate.</summary>
    internal static int Refill(int lo, int hi, bool front) =>
        lo > hi ? -1 : front ? lo : hi;

    /// <summary>All remaining left indices precede every right index. A tied cost favors the left.</summary>
    internal static bool PickLeft(int left, int right) => left <= right;

    /// <summary>Queue a half-open range by cost and then by original position.</summary>
    internal static Window Candidates(int[] costs, int start, int end)
    {
        var window = new Window();
        for (int i = start; i < end; i++)
            window.Enqueue(i, (costs[i], i));
        return window;
    }

    /// <summary>Remove the cheapest eligible worker and replenish the winning side.</summary>
    internal static int Hire(int[] costs, Window left, Window right, int lo, int hi)
    {
        bool front = right.Count == 0 || left.Count > 0 &&
            PickLeft(costs[left.Peek()], costs[right.Peek()]);
        var window = front ? left : right;
        int worker = window.Dequeue();
        int next = Refill(lo, hi, front);
        if (next >= 0) window.Enqueue(next, (costs[next], next));
        return worker;
    }

    /// <summary>Only the interval between the two windows is still unseen.</summary>
    public long TotalCost(int[] costs, int k, int candidates)
    {
        int lo = candidates, hi = Math.Max(lo, costs.Length - candidates) - 1;
        var left = Candidates(costs, 0, lo);
        var right = Candidates(costs, hi + 1, costs.Length);
        long total = 0;
        for (int round = 0; round < k; round++)
        {
            int worker = Hire(costs, left, right, lo, hi);
            total += costs[worker];
            if (lo <= hi)
            {
                if (worker < lo) lo++;
                else hi--;
            }
        }
        return total;
    }
}
