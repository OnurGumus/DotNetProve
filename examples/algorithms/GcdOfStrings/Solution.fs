namespace LeetCode.GcdOfStrings

open System

/// Every common repeating block must be a prefix of both strings.
type Solution() =
    /// Compare the first block to the shared prefix and each later block to its predecessor.
    static member private Matches(text: string, source: string, size: int) =
        let mutable ok = true
        let mutable i = 0
        while ok && i < text.Length do
            let expected = if i < size then source[i] else text[i-size]
            if text[i] <> expected then ok <- false
            i <- i + 1
        ok

    /// Test longer prefixes first. Size zero produces the empty answer.
    member _.GcdOfStrings(a: string, b: string) =
        let mutable size = Math.Min(a.Length, b.Length)
        let mutable found = false
        while not found && size > 0 do
            if a.Length % size = 0 && b.Length % size = 0 &&
               Solution.Matches(a, a, size) && Solution.Matches(b, a, size) then
                found <- true
            else
                size <- size - 1
        a.Substring(0, size)
