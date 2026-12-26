module LeetCode.MoveZeroes.Proof

open System

/// Count earlier nonzero values to predict a surviving entry's destination.
/// Check the trailing zeroes using the same arbitrary index.
[<Prove; NoThrow; NoOverflow>]
let StableOrder (nums: int[]) (k: int) =
    Prove.Assume(1 <= nums.Length && nums.Length <= 10000)
    Prove.Assume(0 <= k && k < nums.Length)
    let original = nums[k]
    let rank = k - nums.AsSpan(0, k).Count(0)
    let count = nums.Length - nums.AsSpan().Count(0)
    Solution().MoveZeroes(nums)
    0 <= count && count <= nums.Length &&
    (original = 0 || (0 <= rank && rank < count && nums[rank] = original)) &&
    (k < count || nums[k] = 0)
