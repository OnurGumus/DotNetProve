module LeetCode.KthLargest.Proof

open System.Diagnostics.Contracts
open System.Linq

/// Each occurrence of a repeated value contributes to the rank.
let private rank (nums: int[]) limit = nums.Count(fun x -> x > limit)

/// Fewer than k entries beat the answer. Including ties reaches rank k.
[<Prove; NoThrow; NoOverflow>]
let ThresholdRank (nums: int[]) (k: int) =
    Prove.Assume(1 <= k && k <= nums.Length && nums.Length <= 100000)
    Prove.Assume(Contract.ForAll(0, nums.Length, fun i -> -10000 <= nums[i] && nums[i] <= 10000))
    Prove.Modifies(nums, 0, 0)
    let value = Solution().FindKthLargest(nums, k)
    -10000 <= value && value <= 10000 &&
        rank nums value < k && rank nums (value - 1) >= k

[<LoopProof("FindKthLargest")>]
let FindKthLargestLoop (nums: int[]) (k: int) (low: int) (high: int) =
    Prove.Invariant(-10000 <= low && low < high && high <= 10001)
    Prove.Invariant(Solution.Above(nums, low - 1) >= k)
    Prove.Invariant(Solution.Above(nums, high - 1) < k)
    int64 (Checked.(-) high low)
