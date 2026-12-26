/// <summary>LeetCode 2542. Sweep possible minimum values downward and retain the largest k contributions.</summary>
public class Solution
{
    /// <summary>Remove one minimum from k plus one candidates. The sum can exceed Int32.</summary>
    internal static long Trim(long sum, int minimum) => sum - minimum;

    /// <summary>At each threshold all retained indices qualify. Score only full selections.</summary>
    public long MaxScore(int[] nums1, int[] nums2, int k)
    {
        var top = new PriorityQueue<int, int>();
        long sum = 0, best = 0;
        foreach (int i in Enumerable.Range(0, nums1.Length).OrderByDescending(i => nums2[i]))
        {
            top.Enqueue(nums1[i], nums1[i]);
            sum += nums1[i];
            if (top.Count > k) sum = Trim(sum, top.Dequeue());
            if (top.Count == k) best = Math.Max(best, sum * nums2[i]);
        }
        return best;
    }
}
