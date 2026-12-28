namespace LeetCode.CountingBits

open System

/// LeetCode 338. Delete the lowest binary digit to reuse a smaller answer.
type Solution() =
    /// Every positive entry depends on a strictly smaller index already filled in.
    member _.CountBits(n: int) =
        let counts = Array.zeroCreate<int> (n + 1)
        let mutable i = 1
        while i < counts.Length do
            counts[i] <- counts[i >>> 1] + (i &&& 1)
            i <- i + 1
        counts
