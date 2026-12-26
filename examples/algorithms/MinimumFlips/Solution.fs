namespace LeetCode.MinimumFlips

/// LeetCode 1318. Treat each column of bits as a separate repair.
type Solution() =
    /// Both ones must change when the target bit is zero.
    static member internal Repair(a: int, b: int, c: int) = if c = 0 then a + b else 1 - (a ||| b)

    /// Consume one column per shift, starting with the least significant bit.
#if PROOF
    member _.MinFlips(a: int, b: int, c: int, costs: int[]) =
#else
    member _.MinFlips(a: int, b: int, c: int) =
#endif
        let mutable flips = 0
        let mutable i = 0
        while i < 30 do
#if PROOF
            Prove.Invariant(0 <= i && i <= 30 && flips = costs[i])
            Prove.Decreases(int64 (30 - i))
#endif
            flips <- flips + Solution.Repair((a >>> i) &&& 1, (b >>> i) &&& 1, (c >>> i) &&& 1)
            i <- i + 1
        flips
