module LeetCode.MaxScore.Proof

open System

/// Maximize the selected sum times the least selected weight over all k indices.
[<Prove; NoThrow; NoOverflow>]
let BestSelection (values: int[]) (weights: int[]) (k: int) =
    Prove.Assume(Prove.ScoredPairs(values, weights, k, 100000, 100000))
    Prove.MaximumScore(values, weights, k, Solution().MaxScore(values, weights, k))

/// Removing a minimum preserves at least as much sum as removing any other entry.
[<Prove; NoThrow; NoOverflow>]
let OptimalEviction (sum: int64) (minimum: int) (other: int) =
    Prove.Assume(0 <= minimum && minimum <= other && other <= 100000)
    Prove.Assume(0L <= sum && sum <= 10000000000L)
    Solution.Trim(sum, minimum) >= sum - int64 other &&
        Solution.Trim(sum, minimum) + int64 minimum = sum

/// Every discarded value stays below every retained one, including when the newcomer is evicted.
[<Prove; NoThrow; NoOverflow>]
let TopPartition (oldMin: int) (discarded: int) (incoming: int) (retained: int) (sum: int64) =
    Prove.Assume(0 <= discarded && discarded <= oldMin && oldMin <= 100000)
    Prove.Assume(0 <= incoming && incoming <= 100000 && 0 <= retained && retained <= 100000)
    Prove.Assume(retained >= oldMin)
    Prove.Assume(int64 oldMin <= sum && sum <= 9999900000L)
    let removed = min oldMin incoming
    let next = Solution.Trim(sum + int64 incoming, removed)
    discarded <= retained && (incoming < oldMin || discarded <= incoming) &&
        removed <= retained && sum <= next && next <= 10000000000L &&
        (if incoming > oldMin then next - sum = int64 incoming - int64 oldMin else next = sum)

/// Keep the best full prefix score with a wide product even at the maximum threshold.
[<Prove; NoThrow; NoOverflow>]
let ThresholdRecord (best: int64) (sum: int64) (threshold: int) =
    Prove.Assume(0L <= best && best <= 1000000000000000L)
    Prove.Assume(0L <= sum && sum <= 10000000000L)
    Prove.Assume(0 <= threshold && threshold <= 100000)
    let next = Solution.Record(best, sum, threshold)
    next >= best && next >= sum * int64 threshold &&
        (next = best || next = sum * int64 threshold)
