namespace LeetCode.RemoveStars

open System

/// LeetCode 2390. Reuse the live prefix as a stack of surviving letters.
type Solution() =
    /// A pop leaves stale text beyond the live prefix. Only the prefix becomes the answer.
    member _.RemoveStars(s: string) =
        let stack = Array.zeroCreate<char> s.Length
        let mutable size = 0
        let mutable i = 0
        while i < s.Length do
            if s[i] = '*' then size <- size - 1
            else
                stack[size] <- s[i]
                size <- size + 1
            i <- i + 1
        String(stack, 0, size)
