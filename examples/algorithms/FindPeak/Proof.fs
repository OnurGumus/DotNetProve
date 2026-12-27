module LeetCode.FindPeak.Proof

open System
open System.Diagnostics.Contracts

/// Compare only real neighbors. A singleton is a peak even at the minimum representable integer.
[<Prove; NoThrow; NoOverflow>]
let StrictPeak (nums: int[]) =
    Prove.Assume(1 <= nums.Length && nums.Length <= 1000)
    Prove.Assume(Contract.ForAll(1, nums.Length, fun i -> nums[i - 1] <> nums[i]))
    Prove.Modifies(nums, 0, 0)
    let p = Solution().FindPeakElement(nums)
    0 <= p && p < nums.Length && (p = 0 || nums[p] > nums[p - 1]) &&
        (p = nums.Length - 1 || nums[p] > nums[p + 1])

[<LoopProof("FindPeakElement")>]
let FindPeakElementLoop (nums: int[]) (lo: int) (hi: int) =
    Prove.Invariant(0 <= lo && lo <= hi && hi < nums.Length)
    Prove.Invariant(lo = 0 || nums[lo - 1] < nums[lo])
    Prove.Invariant(hi = nums.Length - 1 || nums[hi] > nums[hi + 1])
    int64 (hi - lo)
