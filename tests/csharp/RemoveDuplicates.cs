using System.Diagnostics.Contracts;

public static class Compaction
{
    static int RemoveDuplicates(int[] nums)
    {
        int k = 1;
        for (int i = 1; i < nums.Length; i++)
        {
            if (nums[i] != nums[k - 1])
                nums[k++] = nums[i];
        }
        return k;
    }

    [Prove, NoThrow, NoOverflow]
    static bool DistinctPrefix(int[] nums, int value)
    {
        Prove.Assume(nums != null && nums.Length >= 1 && nums.Length <= 30_000);
        Prove.Assume(Contract.ForAll(0, nums.Length, t => t == 0 || nums[t - 1] <= nums[t]));

        // Membership agrees for every value. Strict order then gives exactly
        // one copy of each original value and fixes the returned length.
        bool absent = Contract.ForAll(0, nums.Length, t => nums[t] != value);
        int k = RemoveDuplicates(nums);
        return 1 <= k && k <= nums.Length &&
            Contract.ForAll(0, k, t => t == 0 || nums[t - 1] < nums[t]) &&
            absent == Contract.ForAll(0, k, t => nums[t] != value);
    }

    // This check needs no captured value. Compare against the previous
    // input position and increment the output cursor after the assignment.
    [Prove, NoThrow, NoOverflow]
    static bool StrictCompaction(int[] a)
    {
        Prove.Assume(a != null && a.Length > 0);
        Prove.Assume(Contract.ForAll(0, a.Length, i => i == 0 || a[i - 1] <= a[i]));
        int count = Compact(a);
        return count > 0 && count <= a.Length &&
            Contract.ForAll(0, count, t => t == 0 || a[t - 1] < a[t]);
    }

    static int Compact(int[] a)
    {
        int count = 1;
        for (int i = 1; i < a.Length; i++)
        {
            if (a[i] > a[i - 1])
            {
                a[count] = a[i];
                count++;
            }
        }
        return count;
    }

    [ProveFails("returns false")]
    static bool IncorrectCount()
    {
        int[] nums = { 1 };
        Prove.Assume(Contract.ForAll(0, nums.Length, i => i == 0 || nums[i - 1] <= nums[i]));
        int k = RemoveDuplicates(nums) - 1;
        return k == 1;
    }

    // Reversing the comparison still matches the loop shape. A guessed
    // invariant must be proved before it can justify the result.
    [ProveFails("skipped: inferred loop invariant is not preserved")]
    static bool CopiesDuplicates()
    {
        int[] nums = { 1, 1 };
        Prove.Assume(Contract.ForAll(0, nums.Length, i => i == 0 || nums[i - 1] <= nums[i]));
        int k = CopyEqual(nums);
        return Contract.ForAll(0, k, i => i == 0 || nums[i - 1] < nums[i]);
    }

    static int CopyEqual(int[] nums)
    {
        int k = 1;
        for (int i = 1; i < nums.Length; i++)
        {
            if (nums[i] == nums[k - 1])
                nums[k++] = nums[i];
        }
        return k;
    }
}
