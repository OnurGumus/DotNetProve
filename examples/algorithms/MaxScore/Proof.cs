#if PROOF
static class Proof
{
    /// <summary>Maximize the selected sum times the least selected weight over all k indices.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool BestSelection(int[] values, int[] weights, int k)
    {
        Prove.Assume(Prove.ScoredPairs(values, weights, k, 100000, 100000));
        return Prove.MaximumScore(values, weights, k, new Solution().MaxScore(values, weights, k));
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
