module LeetCode.MaxAverage.Proof

open System.Diagnostics.Contracts

/// Compare with every full block, preserving the fractional part of the mean.
[<Prove; NoThrow; NoOverflow>]
let BestMean (nums: int[]) (k: int) =
    Prove.Assume(1 <= k && k <= nums.Length && nums.Length <= 100000)
    Prove.Assume(Contract.ForAll(0, nums.Length, fun i -> -10000 <= nums[i] && nums[i] <= 10000))
    Prove.Modifies(nums, 0, 0)
    let best = Prove.Max(Prove.Sum(Prove.Windows(nums, k)))
    Solution().FindMaxAverage(nums, k) = float best / float k
