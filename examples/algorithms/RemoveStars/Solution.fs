namespace LeetCode.RemoveStars

open System

/// LeetCode 2390. Reuse the live prefix as a stack of surviving letters.
type Solution() =
    /// A pop leaves stale text beyond the live prefix. Only the prefix becomes the answer.
#if PROOF
    member _.RemoveStars(s: string, depth: int[], p: int) =
        let survives =
            s[p] <> '*' && System.Diagnostics.Contracts.Contract.ForAll(
                p + 1, depth.Length, fun j -> depth[j] > depth[p])
#else
    member _.RemoveStars(s: string) =
#endif
        let stack = Array.zeroCreate<char> s.Length
        let mutable size = 0
        let mutable i = 0
        while i < s.Length do
#if PROOF
            Prove.Invariant(size = depth[i] && 0 <= size && size <= i)
            Prove.Invariant(not survives || i <= p || 0 <= depth[p] && depth[p] < size && depth[p] < stack.Length && stack[depth[p]] = s[p])
            Prove.Modifies(stack, 0, stack.Length)
#endif
            if s[i] = '*' then size <- size - 1
            else
                stack[size] <- s[i]
                size <- size + 1
            i <- i + 1
        String(stack, 0, size)
