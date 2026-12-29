module LeetCode.MaxAverage.Proof

open System.Diagnostics.Contracts

/// Compare with every full block, preserving the fractional part of the mean.
[<Prove; NoThrow; NoOverflow>]
let BestMean (nums: int[]) (k: int) =
    Prove.Assume(1 <= k && k <= nums.Length && nums.Length <= 100000)
    Prove.Assume(Prove.AllBetween(nums, -10000, 10000))
    Prove.ReadOnly(nums)
    let best = Prove.Max(Prove.Sum(Prove.Windows(nums, k)))
    Solution().FindMaxAverage(nums, k) = float best / float k
