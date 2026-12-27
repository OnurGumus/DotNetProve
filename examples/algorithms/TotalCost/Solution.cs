/// <summary>LeetCode 2462. Split eligible workers into two disjoint queues and replenish only the winning side.</summary>
public class Solution
{
    /// <summary>An empty unseen interval cannot supply another candidate.</summary>
    internal static int Refill(int lo, int hi, bool front) =>
        lo > hi ? -1 : front ? lo : hi;

    /// <summary>All remaining left indices precede every right index. A tied cost favors the left.</summary>
    internal static bool PickLeft(int left, int right) => left <= right;

    /// <summary>Order each side by cost and original index. The unseen interval prevents duplicates.</summary>
    public long TotalCost(int[] costs, int k, int candidates)
    {
        var left = new PriorityQueue<int, (int, int)>();
        var right = new PriorityQueue<int, (int, int)>();
        int lo = 0, hi = costs.Length - 1;
        void Fill(bool front)
        {
            int i = Refill(lo, hi, front);
            if (i < 0) return;
            if (front) lo++; else hi--;
            (front ? left : right).Enqueue(i, (costs[i], i));
        }
        for (int i = 0; i < candidates; i++) Fill(true);
        for (int i = 0; i < candidates; i++) Fill(false);
        long total = 0;
        for (int round = 0; round < k; round++)
        {
            bool front = right.Count == 0 || left.Count > 0 &&
                PickLeft(costs[left.Peek()], costs[right.Peek()]);
            total += costs[(front ? left : right).Dequeue()];
            Fill(front);
        }
        return total;
    }
}
