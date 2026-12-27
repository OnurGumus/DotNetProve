module LeetCode.SingleNumber.Proof

open System
open System.Diagnostics.Contracts

/// Any selected output bit is set exactly when the number of input occurrences of that bit is odd.
[<Prove; NoThrow; NoOverflow>]
let OddMultiplicityBit (nums: int[]) (bit: int) (parity: bool[]) =
    Prove.Assume(1 <= nums.Length && nums.Length <= 30000)
    Prove.Assume(0 <= bit && bit < 32)
    Prove.Assume(parity.Length = nums.Length + 1 && not parity[0])
    let mask = 1 <<< bit
    Prove.Assume(Contract.ForAll(0, nums.Length, fun i -> parity[i + 1] = (parity[i] <> ((nums[i] &&& mask) <> 0))))
    let answer = Solution().SingleNumber(nums)
    ((answer &&& mask) <> 0) = parity[nums.Length]

[<LoopProof("SingleNumber")>]
let SingleNumberLoop (nums: int[]) (i: int) (unique: int) (bit: int) (parity: bool[]) =
    let mask = 1 <<< bit
    Prove.Invariant(0 <= i && i <= nums.Length)
    Prove.Invariant(((unique &&& mask) <> 0) = parity[i])
    int64 (nums.Length - i)
