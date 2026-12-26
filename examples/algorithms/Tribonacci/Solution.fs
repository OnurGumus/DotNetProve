namespace LeetCode.Tribonacci

/// LeetCode 1137. Remember the last three values of the recurrence.
type Solution() =
    /// Before step i the three registers hold exactly the three terms that determine it.
#if PROOF
    // The reference table is read only by the invariant.
    member _.Tribonacci(n: int, terms: int[]) =
#else
    member _.Tribonacci(n: int) =
#endif
        if n < 2 then n
        else
            let mutable a = 0
            let mutable b = 1
            let mutable c = 1
            let mutable i = 3
            while i <= n do
#if PROOF
                Prove.Invariant(3 <= i && i <= n + 1)
                Prove.Invariant(a = terms[i - 3] && b = terms[i - 2] && c = terms[i - 1])
                Prove.Decreases(int64 (n + 1 - i))
#endif
                let next = a + b + c
                a <- b
                b <- c
                c <- next
                i <- i + 1
            c
