namespace LeetCode.CountingBits

open System

/// LeetCode 338. Delete the lowest binary digit to reuse a smaller answer.
type Solution() =
    /// Every positive entry depends on a strictly smaller index already filled in.
    member _.CountBits(n: int) =
        let counts = Array.zeroCreate<int> (n + 1)
        let mutable i = 1
        while i < counts.Length do
#if PROOF
            Prove.Invariant(1 <= i && i <= counts.Length)
            Prove.Invariant(counts[0] = 0)
            Prove.Invariant(System.Diagnostics.Contracts.Contract.ForAll(1, i, fun j ->
                0 <= counts[j] && counts[j] <= j && int64 counts[j] = int64 counts[j / 2] + int64 (j % 2)))
            Prove.Decreases(int64 (counts.Length - i))
#endif
            counts[i] <- counts[i >>> 1] + (i &&& 1)
            i <- i + 1
        counts
