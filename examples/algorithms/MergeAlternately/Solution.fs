namespace LeetCode.MergeAlternately

open System

/// Alternate through the common length, then append the longer word's tail.
type Solution() =
    /// Each complete pair consumes one character from each input.
    static member Interleave(a: string, b: string) =
        let output = Array.zeroCreate<char> (a.Length + b.Length)
        let pairs = Math.Min(a.Length, b.Length)
        let mutable i = 0
        while i < output.Length do
            if i < 2 * pairs then
                if i % 2 = 0 then output[i] <- a[i/2]
                else output[i] <- b[i/2]
            elif a.Length > b.Length then output[i] <- a[i-pairs]
            else output[i] <- b[i-pairs]
            i <- i + 1
        output

    /// The returned string includes every slot of the interleaved buffer.
    member _.MergeAlternately(a: string, b: string) =
        String(Solution.Interleave(a, b))
