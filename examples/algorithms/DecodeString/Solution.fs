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

    static member private Close(parent: string, child: string, times: int) =
        let result = Array.zeroCreate<char> (Solution.Capacity(parent.Length, child.Length, times))
        let mutable start = Solution.Append(result, 0, parent)
        for _ = 1 to times do
            start <- Solution.Append(result, start, child)
        String(result)

    /// Restore a parent only when all nested repetitions have been expanded.
    member _.DecodeString(s: string) =
        let frames = Stack<string * int>()
        let mutable text = ""
        let mutable count = 0
        for c in s do
            match c with
            | '[' ->
                frames.Push((text, count))
                text <- ""
                count <- 0
            | ']' ->
                let parent, times = frames.Pop()
                text <- Solution.Close(parent, text, times)
            | _ when Char.IsAsciiDigit c -> count <- Solution.AppendDigit(count, c)
            | _ -> text <- text + string c
        text
