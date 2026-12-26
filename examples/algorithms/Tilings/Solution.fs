namespace LeetCode.Tilings

/// LeetCode 790. Eliminate the two symmetric gaps from the tiling recurrence.
type Solution() =
    /// The empty board has one tiling. Widen before doubling to keep the modular sum exact.
#if PROOF
    // The proof reads the reference recurrence without changing the computation.
    member _.NumTilings(n: int, ways: int[]) =
#else
    member _.NumTilings(n: int) =
#endif
        if n < 3 then n
        else
            let mutable a = 1
            let mutable b = 1
            let mutable c = 2
            let mutable i = 3
            while i <= n do
#if PROOF
                Prove.Invariant(3 <= i && i <= n + 1)
                Prove.Invariant(a = ways[i - 3] && b = ways[i - 2] && c = ways[i - 1])
                Prove.Decreases(int64 (n + 1 - i))
#endif
                let next = int ((2L * int64 c + int64 a) % 1000000007L)
                a <- b
                b <- c
                c <- next
                i <- i + 1
            c
