#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>Checks both feasibility and optimality for one more house.</summary>
    /// <remarks>A total larger than both choices would satisfy the inequalities
    /// alone. Equality with one choice rules out that impossible payout.</remarks>
    static bool OptimalChoice(int earlier, int skip, int cash, int total)
    {
        long take = (long)earlier + cash;
        return total >= skip && total >= take && (total == skip || total == take);
    }

    /// <summary>Builds a reference table with one entry per prefix.</summary>
    /// <remarks>Slot k + 1 covers the first k houses. Two zeroes let us
    /// skip the neighbor even at the first house. The prover checks the
    /// choice and the payout bound for every completed entry.</remarks>
    static int[] PrefixTotals(int[] nums)
    {
        var totals = new int[nums.Length + 2];
        for (int i = 0; i < nums.Length; i++)
        {
            Prove.Invariant(totals[0] == 0 && totals[1] == 0);
            Prove.Invariant(0 <= totals[i] && totals[i] <= totals[i + 1] && totals[i + 1] <= 400 * i);
            Prove.Invariant(Contract.ForAll(0, i, k =>
                OptimalChoice(totals[k], totals[k + 1], nums[k], totals[k + 2])));

            int skip = totals[i + 1], take = totals[i] + nums[i];
            totals[i + 2] = skip >= take ? skip : take;
        }
        return totals;
    }

    /// <summary>Proves that no legal selection earns more than Rob returns.</summary>
    /// <remarks>The prover chooses any legal Boolean mask. Rob never sees the mask,
    /// so the same answer must beat or tie every possible competitor.</remarks>
    [Prove, NoThrow, NoOverflow]
    static bool UpperBound(int[] nums, bool[] chosen)
    {
        Prove.Assume(1 <= nums.Length && nums.Length <= 100);
        Prove.Assume(Contract.ForAll(0, nums.Length, i => 0 <= nums[i] && nums[i] <= 400));
        Prove.Assume(chosen.Length == nums.Length);
        Prove.Assume(Contract.ForAll(1, chosen.Length, i => !chosen[i - 1] || !chosen[i]));
        Prove.Modifies(nums, 0, 0);

        int[] totals = PrefixTotals(nums);
        int result = new Solution().Rob(nums);
        Contract.Assert(result == totals[nums.Length + 1]);

        // Upper bound. If the previous house was skipped, the same plan
        // also fits in the shorter prefix.
        int sum = 0;
        for (int i = 0; i < nums.Length; i++)
        {
            Prove.Invariant(0 <= sum && sum <= 400 * i);
            Prove.Invariant(sum <= totals[i + 1]);
            Prove.Invariant((i > 0 && chosen[i - 1]) || sum <= totals[i]);
            if (chosen[i]) sum += nums[i];
        }

        return sum <= result;
    }

    /// <summary>Constructs a legal selection that earns the reported amount.</summary>
    /// <remarks>After each decision, money already collected plus the optimum
    /// for the remaining prefix must still equal the original answer.</remarks>
    [Prove, NoThrow, NoOverflow]
    static bool Attainable(int[] nums)
    {
        Prove.Assume(1 <= nums.Length && nums.Length <= 100);
        Prove.Assume(Contract.ForAll(0, nums.Length, i => 0 <= nums[i] && nums[i] <= 400));
        Prove.Modifies(nums, 0, 0);

        int[] totals = PrefixTotals(nums);
        int result = new Solution().Rob(nums);
        Contract.Assert(result == totals[nums.Length + 1]);

        // Attainability. Walk backwards, skipping the neighbor whenever
        // we collect a house. Both empty prefixes have total zero.
        int left = nums.Length, collected = 0;
        int lastPicked = nums.Length + 1;
        while (left > 0)
        {
            // Taking the first house can move one step past the empty prefix.
            Prove.Invariant(-1 <= left);
            Prove.Invariant(left < lastPicked);
            Prove.Invariant(0 <= collected && collected <= 400 * (nums.Length - left));
            Prove.Invariant((long)collected + totals[left + 1] == result);
            // A tie lets us skip. A strict increase forces the final house.
            if (totals[left + 1] == totals[left])
                left--;
            else
            {
                int index = left - 1;
                Contract.Assert(index + 1 < lastPicked);
                lastPicked = index;
                collected += nums[index];
                left -= 2;
            }
        }
        return collected == result;
    }
}
#endif
