module LeetCode.KthLargest.Proof

open System.Diagnostics.Contracts
open System.Linq

/// Each occurrence of a repeated value contributes to the rank.
let private rank (nums: int[]) limit = nums.Count(fun x -> x > limit)

/// Fewer than k entries beat the answer. Including ties reaches rank k.
[<Prove; NoThrow; NoOverflow>]
let ThresholdRank (nums: int[]) (k: int) =
    Prove.Assume(1 <= k && k <= nums.Length && nums.Length <= 100000)
    Prove.Assume(Prove.AllBetween(nums, -10000, 10000))
    Prove.ReadOnly(nums)
    let value = Solution().FindKthLargest(nums, k)
    -10000 <= value && value <= 10000 &&
        rank nums value < k && rank nums (value - 1) >= k
