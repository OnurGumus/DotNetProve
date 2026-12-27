namespace LeetCode.Tilings

/// LeetCode 790. Eliminate the two symmetric gaps from the tiling recurrence.
type Solution() =
    /// The empty board has one tiling. Widen before doubling to keep the modular sum exact.
    member _.NumTilings(n: int) =
        if n < 3 then n
        else
            let mutable a = 1
            let mutable b = 1
            let mutable c = 2
            let mutable i = 3
            while i <= n do
                let next = int ((2L * int64 c + int64 a) % 1000000007L)
                a <- b
                b <- c
                c <- next
                i <- i + 1
            c
