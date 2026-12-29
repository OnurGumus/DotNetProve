/// <summary>LeetCode 216. Build increasing digit sequences so each subset has one representation.</summary>
public class Solution
{
    /// <summary>Even the smallest remaining digit must fit. Enough larger digits must remain.</summary>
    internal static bool CanStart(int first, int left, int sum) => first + left <= 10 && first <= sum;

    internal static int[] Snapshot(int[] digits) => digits.AsSpan().ToArray();

    /// <summary>After choosing d, continue at d + 1 to exclude repeats and permutations.</summary>
    public IList<IList<int>> CombinationSum3(int k, int n)
    {
        var result = new List<IList<int>>();
        var digits = new int[k];
        Choose(digits, result, 1, k, n);
        return result;
    }

    private static void Choose(int[] digits, List<IList<int>> result, int first, int left, int sum)
    {
        if (left == 0)
        {
            if (sum == 0) result.Add(Snapshot(digits));
            return;
        }
        for (int d = first; CanStart(d, left, sum); d++)
        {
            digits[digits.Length - left] = d;
            Choose(digits, result, d + 1, left - 1, sum - d);
        }
    }
}
