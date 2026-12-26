namespace LeetCode.SingleNumber

/// LeetCode 136. Fold the array with XOR so duplicate bits cancel.
type Solution() =
    /// XOR acts independently on each bit, including the sign bit.
#if PROOF
    // Observe one arbitrary bit through the scan without using it in the computation.
    member _.SingleNumber(nums: int[], mask: int, parity: bool[]) =
#else
    member _.SingleNumber(nums: int[]) =
#endif
        let mutable unique = 0
        let mutable i = 0
        while i < nums.Length do
#if PROOF
            Prove.Invariant(0 <= i && i <= nums.Length)
            Prove.Invariant(((unique &&& mask) <> 0) = parity[i])
            Prove.Decreases(int64 (nums.Length - i))
#endif
            unique <- unique ^^^ nums[i]
            i <- i + 1
        unique
