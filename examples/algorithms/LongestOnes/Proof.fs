module LeetCode.LongestOnes.Proof

open System
open System.Diagnostics.Contracts

/// Every affordable competitor fits within the record, and a real window attains it.
[<Prove; NoThrow; NoOverflow>]
let LongestAffordable (nums: int[]) (k: int) (a: int) (b: int) =
    Prove.Assume(1 <= nums.Length && nums.Length <= 100000 && 0 <= k && k <= nums.Length)
    Prove.Assume(0 <= a && a <= b && b <= nums.Length)
    Prove.Assume(Contract.ForAll(0, nums.Length, fun i -> nums[i] = 0 || nums[i] = 1))
    Prove.Modifies(nums, 0, 0)
    let cost = nums.AsSpan(a, b-a).Count(0)
    let length = Solution().LongestOnes(nums, k)
    0 <= length && length <= nums.Length && (cost > k || length >= b-a) &&
    Contract.Exists(0, nums.Length - length + 1, fun start -> nums.AsSpan(start, length).Count(0) <= k)
