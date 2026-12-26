module LeetCode.MaxScore.Proof

open System

/// Removing a minimum preserves at least as much sum as removing any other entry.
[<Prove; NoThrow; NoOverflow>]
let OptimalEviction (sum: int64) (minimum: int) (other: int) =
    Prove.Assume(0 <= minimum && minimum <= other && other <= 100000)
    Prove.Assume(0L <= sum && sum <= 10000000000L)
    Solution.Trim(sum, minimum) >= sum - int64 other &&
        Solution.Trim(sum, minimum) + int64 minimum = sum
