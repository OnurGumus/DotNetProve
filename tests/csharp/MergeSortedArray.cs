using System.Diagnostics.Contracts;

public static class BackwardMerge
{
    static void Merge(int[] nums1, int m, int[] nums2, int n)
    {
        int i = m, j = n;
        while (j > 0)
        {
            int dest = i + j - 1;
            if (i > 0 && nums1[i - 1] > nums2[j - 1])
                nums1[dest] = nums1[--i];
            else
                nums1[dest] = nums2[--j];
        }
    }

    // For any cutoff x, a and b are the counts of input elements <= x.
    // Every sorted prefix has such a cut, including empty and all-equal inputs.
    // The result must cross x at exactly a + b, for every position k.
    [Prove, NoThrow, NoOverflow]
    static bool MergePreservesRanks(int[] nums1, int m, int[] nums2, int n,
                                    int x, int a, int b, int k)
    {
        Prove.Assume(nums1 != null && nums2 != null);
        Prove.Assume(0 <= m && m <= 200 && 0 <= n && n <= 200);
        Prove.Assume(m + n >= 1 && m + n <= 200);
        Prove.Assume(nums1.Length == m + n && nums2.Length == n);
        Prove.Assume(0 <= a && a <= m && 0 <= b && b <= n);
        Prove.Assume(0 <= k && k < nums1.Length);
        Prove.Assume(Contract.ForAll(0, m, t => (nums1[t] <= x) == (t < a)));
        Prove.Assume(Contract.ForAll(0, n, t => (nums2[t] <= x) == (t < b)));
        Merge(nums1, m, nums2, n);
        return (nums1[k] <= x) == (k < a + b);
    }

    [Prove, NoThrow, NoOverflow]
    static bool MergeSorted(int[] nums1, int m, int[] nums2, int n, int index)
    {
        Prove.Assume(nums1 != null && nums2 != null);
        Prove.Assume(0 <= m && m <= 200 && 0 <= n && n <= 200);
        Prove.Assume(1 <= m + n && m + n <= 200);
        Prove.Assume(nums1.Length == m + n && nums2.Length == n);
        Prove.Assume(Contract.ForAll(0, m, k => k == 0 || nums1[k - 1] <= nums1[k]));
        Prove.Assume(Contract.ForAll(0, n, k => k == 0 || nums2[k - 1] <= nums2[k]));

        Prove.Assume(0 <= index && index <= n);
        int saved = index < n ? nums2[index] : 0;
        Merge(nums1, m, nums2, n);
        return (index == n || nums2[index] == saved) &&
            Contract.ForAll(0, nums1.Length, k => k == nums1.Length - 1 || nums1[k] <= nums1[k + 1]);
    }
}
