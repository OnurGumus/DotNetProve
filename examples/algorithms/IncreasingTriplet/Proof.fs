module LeetCode.IncreasingTriplet.Proof

open System.Diagnostics.Contracts

/// Choose a middle index with a smaller predecessor and a larger successor.
[<Prove; NoThrow; NoOverflow>]
let ExactlyWhenPresent (nums: int[]) =
    Prove.Assume(1 <= nums.Length && nums.Length <= 500000)
    Prove.Modifies(nums, 0, 0)
    let expected =
        Contract.Exists(0, nums.Length, fun j ->
            Contract.Exists(0, j, fun i -> nums[i] < nums[j]) &&
            Contract.Exists(j + 1, nums.Length, fun k -> nums[j] < nums[k]))
    Solution().IncreasingTriplet(nums) = expected
