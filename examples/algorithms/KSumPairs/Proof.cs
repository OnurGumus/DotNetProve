#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>How much does one more occurrence increase its group's optimum?</summary>
    /// <remarks>Distinct partners can use every copy of the scarcer value.
    /// Equal partners consume two copies from a single supply.</remarks>
    static int Gain(int[] nums, int k, int i)
    {
        int value = nums[i], partner = k - value;
        var prefix = nums.AsSpan(0, i);
        int copies = prefix.Count(value);
        if (value == partner) return (copies + 1) / 2 - copies / 2;
        int others = prefix.Count(partner);
        return Math.Min(copies + 1, others) - Math.Min(copies, others);
    }

    /// <summary>Each arrival changes exactly one group. Adding its gain to
    /// the preceding optimum gives the optimum for the longer prefix.</summary>
    static int[] Optima(int[] nums, int k)
    {
        var best = new int[nums.Length + 1];
        for (int i = 0; i < nums.Length; i++)
        {
            Prove.Invariant(best[0] == 0 && 0 <= best[i] && best[i] <= i);
            Prove.Invariant(Contract.ForAll(0, i, j =>
                best[j + 1] == (long)best[j] + Gain(nums, k, j)));
            best[i + 1] = best[i] + Gain(nums, k, i);
        }
        return best;
    }

    /// <summary>Check the dictionary scan against the sum of the independent
    /// group optima. No two groups can compete for the same index.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool MaximumPairs(int[] nums, int k)
    {
        Prove.Assume(1 <= nums.Length && nums.Length <= 100000 && 1 <= k && k <= 1000000000);
        Prove.Assume(Contract.ForAll(0, nums.Length, i => 1 <= nums[i] && nums[i] <= 1000000000));
        Prove.Modifies(nums, 0, 0);
        var best = Optima(nums, k);
        return new Solution().MaxOperations(nums, k) == best[nums.Length];
    }
}
#endif
