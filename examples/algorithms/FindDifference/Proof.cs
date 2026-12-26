#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>Check membership, the value range and uniqueness on the returned row.</summary>
    /// <remarks>Membership alone would accept two copies of a qualifying value.
    /// Strictly increasing neighbors exclude duplicates anywhere in the row.</remarks>
    static bool ExactRow(IList<int> row, int value, bool belongs) =>
        Contract.Exists(0, row.Count, i => row[i] == value) == belongs &&
        Contract.ForAll(0, row.Count, i => -1000 <= row[i] && row[i] <= 1000 &&
            (i == 0 || row[i - 1] < row[i]));

    /// <summary>Compare each row against membership in the original arrays.</summary>
    /// <param name="nums1">Values to consider for the first row.</param>
    /// <param name="nums2">Values to consider for the second row. Aliasing is allowed.</param>
    /// <param name="value">Any allowed integer, including one absent from both arrays.</param>
    [Prove, NoThrow, NoOverflow]
    static bool BothDifferences(int[] nums1, int[] nums2, int value)
    {
        Prove.Assume(1 <= nums1.Length && nums1.Length <= 1000);
        Prove.Assume(1 <= nums2.Length && nums2.Length <= 1000);
        Prove.Assume(-1000 <= value && value <= 1000);
        Prove.Assume(Contract.ForAll(0, nums1.Length, j => -1000 <= nums1[j] && nums1[j] <= 1000));
        Prove.Assume(Contract.ForAll(0, nums2.Length, j => -1000 <= nums2[j] && nums2[j] <= 1000));
        Prove.Modifies(nums1, 0, 0);
        Prove.Modifies(nums2, 0, 0);

        bool a = nums1.AsSpan().Count(value) > 0;
        bool b = nums2.AsSpan().Count(value) > 0;
        var result = new Solution().FindDifference(nums1, nums2);
        return result.Count == 2 &&
            ExactRow(result[0], value, a && !b) &&
            ExactRow(result[1], value, b && !a);
    }
}
#endif
