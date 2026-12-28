/// <summary>LeetCode 2542. Sweep possible minimum values downward and retain the largest k contributions.</summary>
public class Solution
{
    /// <summary>A full heap supplies a feasible lower bound at this threshold.</summary>
    internal static long Record(long best, long sum, int threshold) =>
        Math.Max(best, sum * threshold);

    /// <summary>Remove one minimum from k plus one candidates. The sum can exceed Int32.</summary>
    internal static long Trim(long sum, int minimum) => sum - minimum;

    /// <summary>Sort copies together so the original pairing survives ties and aliases.</summary>
    public long MaxScore(int[] nums1, int[] nums2, int k)
    {
        int[] values = (int[])nums1.Clone(), thresholds = (int[])nums2.Clone();
        Array.Sort(thresholds, values);
        Array.Reverse(thresholds);
        Array.Reverse(values);
        return Sweep(values, thresholds, k);
    }

    /// <summary>At each threshold all retained indices qualify. Score only full selections.</summary>
    internal static long Sweep(int[] nums1, int[] nums2, int k)
    {
        var top = new PriorityQueue<int, int>();
        long sum = 0, best = 0;
        for (int i = 0; i < nums1.Length; ++i)
        {
            top.Enqueue(nums1[i], nums1[i]);
            sum += nums1[i];
            if (top.Count > k) sum = Trim(sum, top.Dequeue());
            if (top.Count == k) best = Record(best, sum, nums2[i]);
        }
        return best;
    }
}
