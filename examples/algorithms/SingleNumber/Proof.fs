module LeetCode.SingleNumber.Proof

open System.Diagnostics.Contracts

/// At every prefix, keep a bit exactly when it has appeared an odd number of times.
[<Prove; NoThrow; NoOverflow>]
let OddMultiplicityBit (nums: int[]) (parity: int[]) =
    Prove.Assume(1 <= nums.Length && nums.Length <= 30000)
    Prove.Assume(parity.Length = nums.Length + 1 && parity[0] = 0)
    // Bits set in both operands cancel. Keep those in just one operand.
    Prove.Assume(Contract.ForAll(0, nums.Length, fun i ->
        parity[i + 1] = ((parity[i] &&& (~~~nums[i])) ||| (nums[i] &&& (~~~parity[i])))))
    Solution().SingleNumber(nums) = parity[nums.Length]
