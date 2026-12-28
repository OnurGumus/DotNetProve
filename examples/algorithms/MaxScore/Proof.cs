using System.Diagnostics.Contracts;
#if PROOF
static class Proof
{
    [Prove, NoThrow, NoOverflow]
    static bool BestSelection(int[] values, int[] weights, int k)
    {
        Prove.Assume(1 <= k && k <= values.Length && values.Length <= 100000);
        Prove.Assume(values.Length == weights.Length);
        Prove.Assume(Contract.ForAll(0, values.Length, i =>
            0 <= values[i] && values[i] <= 100000 && 0 <= weights[i] && weights[i] <= 100000));
        long best = new Solution().MaxScore(values, weights, k);
        return best == Prove.MaxOverSubsets(values.Length, k, chosen =>
            Prove.Sum(values, chosen) * Prove.Min(weights, chosen));
    }

    // For every order of the paired inputs, check every full prefix.
    [Prove, NoThrow, NoOverflow]
    static bool PrefixScores(int[] values, int[] weights, int k)
    {
        Prove.Assume(1 <= k && k <= values.Length && values.Length <= 100000);
        Prove.Assume(values.Length == weights.Length);
        Prove.Assume(Contract.ForAll(0, values.Length, i =>
            0 <= values[i] && values[i] <= 100000 && 0 <= weights[i] && weights[i] <= 100000));
        long best = Solution.Sweep(values, weights, k);
        return Contract.ForAll(k - 1, values.Length, i => best >= Prove.SumLargest(values, i + 1, k) * weights[i]) &&
            Contract.Exists(k - 1, values.Length, i => best == Prove.SumLargest(values, i + 1, k) * weights[i]);
    }

    /// <summary>Removing a minimum preserves at least as much sum as removing any other entry.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool OptimalEviction(long sum, int minimum, int other)
    {
        Prove.Assume(0 <= minimum && minimum <= other && other <= 100000);
        Prove.Assume(0L <= sum && sum <= 10000000000L);
        return Solution.Trim(sum, minimum) >= sum - other &&
            Solution.Trim(sum, minimum) + minimum == sum;
    }

    /// <summary>Every discarded value stays below every retained one, including when the newcomer is evicted.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool TopPartition(int oldMin, int discarded, int incoming, int retained, long sum)
    {
        Prove.Assume(0 <= discarded && discarded <= oldMin && oldMin <= 100000);
        Prove.Assume(0 <= incoming && incoming <= 100000 && 0 <= retained && retained <= 100000);
        Prove.Assume(retained >= oldMin);
        Prove.Assume(oldMin <= sum && sum <= 9999900000L);
        int removed = Math.Min(oldMin, incoming);
        long next = Solution.Trim(sum + incoming, removed);
        return discarded <= retained && (incoming < oldMin || discarded <= incoming) &&
            removed <= retained && sum <= next && next <= 10000000000L &&
            (incoming > oldMin ? next - sum == incoming - oldMin : next == sum);
    }

    /// <summary>Keep the best full prefix score with a wide product even at the maximum threshold.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool ThresholdRecord(long best, long sum, int threshold)
    {
        Prove.Assume(0L <= best && best <= 1000000000000000L);
        Prove.Assume(0L <= sum && sum <= 10000000000L);
        Prove.Assume(0 <= threshold && threshold <= 100000);
        long next = Solution.Record(best, sum, threshold);
        return next >= best && next >= sum * threshold &&
            (next == best || next == sum * threshold);
    }
}
#endif
