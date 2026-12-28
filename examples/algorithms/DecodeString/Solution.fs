namespace LeetCode.DecodeString

open System
open System.Collections.Generic

/// LeetCode 394. Remember the outer text and repeat count at each opening bracket.
type Solution() =
    /// Reserve the saved prefix and one slot per character in each copy.
    static member internal Capacity(parent: int, size: int, times: int) =
        parent + times * size

    /// Each digit shifts the previous decimal places one position left.
    static member internal AppendDigit(prefix: int, digit: char) =
        prefix * 10 + int digit - int '0'

    /// Write one complete block and return the next unused position.
    static member internal Append(buffer: char[], start: int, block: string) =
        block.AsSpan().CopyTo(buffer.AsSpan(start))
        start + block.Length

    static member internal Close(parent: string, child: string, times: int) =
        let result = Array.zeroCreate<char> (Solution.Capacity(parent.Length, child.Length, times))
        let mutable start = Solution.Append(result, 0, parent)
        let mutable i = 0
        while i < times do
            start <- Solution.Append(result, start, child)
            i <- i + 1
        String(result)

    /// Restore a parent only when all nested repetitions have been expanded.
    member _.DecodeString(s: string) =
        let frames = Stack<string * int>()
        let mutable text = ""
        let mutable count = 0
        for c in s do
            if Char.IsAsciiDigit(c) then count <- Solution.AppendDigit(count, c)
            elif c = '[' then
                frames.Push((text, count))
                text <- ""
                count <- 0
            elif c = ']' then
                let parent, times = frames.Pop()
                text <- Solution.Close(parent, text, times)
            else text <- text + Char.ToString(c)
        text
