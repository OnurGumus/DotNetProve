module LeetCode.SingleNumber.Proof

open System.Diagnostics.Contracts

/// At every prefix, keep a bit exactly when it has appeared an odd number of times.
[<Prove; NoThrow; NoOverflow>]
let OddMultiplicityBit (nums: int[]) (parity: int[]) (bit: int) =
    Prove.Assume(Prove.LengthBetween(nums, 1, 30000))
    Prove.Assume(parity.Length = nums.Length + 1 && parity[0] = 0)
    Prove.Assume(0 <= bit && bit < 32)
    Prove.ReadOnly(nums)
    // Bits set in both operands cancel. Keep those in just one operand.
    Prove.Assume(Contract.ForAll(0, nums.Length, fun i ->
        parity[i + 1] = ((parity[i] &&& (~~~nums[i])) ||| (nums[i] &&& (~~~parity[i])))))
    let answer = Solution().SingleNumber(nums)
    Contract.Assert((answer = parity[nums.Length]))

    // Count one arbitrary bit in the original input, including the sign bit.
    let mutable count = 0
    let mutable i = 0
    while i < nums.Length do
        Prove.Invariant(0 <= count && count <= i)
        Prove.Invariant((count &&& 1) = ((parity[i] >>> bit) &&& 1))
        count <- count + ((nums[i] >>> bit) &&& 1)
        i <- i + 1
    ((answer >>> bit) &&& 1) = count % 2
