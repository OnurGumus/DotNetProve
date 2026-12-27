/// <summary>LeetCode 2542. Sweep possible minimum values downward and retain the largest k contributions.</summary>
public class Solution
{
    /// <summary>A full heap supplies a feasible lower bound at this threshold.</summary>
    internal static long Record(long best, long sum, int threshold) =>
        Math.Max(best, sum * threshold);

    /// <summary>Remove one minimum from k plus one candidates. The sum can exceed Int32.</summary>
    internal static long Trim(long sum, int minimum) => sum - minimum;

    /// <summary>At each threshold all retained indices qualify. Score only full selections.</summary>
    public long MaxScore(int[] nums1, int[] nums2, int k)
    {
        var top = new PriorityQueue<int, int>();
        long sum = 0, best = 0;
        var values = (int[])nums1.Clone();
        var weights = (int[])nums2.Clone();
        Array.Sort(weights, values);
        for (int i = values.Length - 1; i >= 0; i--)
        {
            top.Enqueue(values[i], values[i]);
            sum += values[i];
            if (top.Count > k) sum = Trim(sum, top.Dequeue());
            if (top.Count == k) best = Record(best, sum, weights[i]);
        }
        return best;
    }
}
