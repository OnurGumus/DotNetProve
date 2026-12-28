namespace LeetCode.Tribonacci

/// LeetCode 1137. Remember the last three values of the recurrence.
type Solution() =
    /// Before step i the three registers hold exactly the three terms that determine it.
    member _.Tribonacci(n: int) =
        if n < 2 then n
        else
            let mutable a = 0
            let mutable b = 1
            let mutable c = 1
            let mutable i = 3
            while i <= n do
                let next = a + b + c
                a <- b
                b <- c
                c <- next
                i <- i + 1
            c
