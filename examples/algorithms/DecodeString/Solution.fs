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

    static member private Step(text: string, count: int, parent: string, times: int, c: char) =
        if Char.IsAsciiDigit(c) then text, Solution.AppendDigit(count, c)
        elif c = '[' then "", 0
        elif c = ']' then Solution.Close(parent, text, times), 0
        else text + Char.ToString(c), count

    /// Restore the innermost saved pair when a block ends.
    member _.DecodeString(s: string) =
        let frames = Stack<string * int>()
        let empty = "", 0
        let mutable state = empty
        let mutable i = 0
        while i < s.Length do
            let c = s[i]
            if c = '[' then frames.Push(state)
            let saved = if c = ']' then frames.Pop() else empty
            state <- Solution.Step(fst state, snd state, fst saved, snd saved, c)
            i <- i + 1
        fst state
