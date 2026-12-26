module LeetCode.DeleteOne.Proof

open System
open System.Diagnostics.Contracts

/// Restore one position to measure the original window, even for an all-ones input.
[<Prove; NoThrow; NoOverflow>]
let ExactlyOneDeletion (nums: int[]) (a: int) (b: int) =
    Prove.Assume(1 <= nums.Length && nums.Length <= 100000)
    Prove.Assume(0 <= a && a < b && b <= nums.Length)
    Prove.Assume(Contract.ForAll(0, nums.Length, fun i -> nums[i] = 0 || nums[i] = 1))
    Prove.Modifies(nums, 0, 0)
    let cost = nums.AsSpan(a, b-a).Count(0)
    let width = Solution().LongestSubarray(nums) + 1
    1 <= width && width <= nums.Length && (cost > 1 || width >= b-a) &&
    Contract.Exists(0, nums.Length - width + 1, fun start -> nums.AsSpan(start, width).Count(0) <= 1)
