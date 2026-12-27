namespace LeetCode.DecodeString

open System
open System.Collections.Generic

/// LeetCode 394. Remember the outer text and repeat count at each opening bracket.
type Solution() =
    /// Reserve the saved prefix and one slot per character in each copy.
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member internal Capacity(parent: int, size: int, times: int) =
        parent + times * size

    /// Each digit shifts the previous decimal places one position left.
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member internal AppendDigit(prefix: int, digit: char) =
        prefix * 10 + int digit - int '0'

    /// Write one complete block and return the next unused position.
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member internal Append(buffer: char[], start: int, block: string) =
        block.AsSpan().CopyTo(buffer.AsSpan(start))
        start + block.Length

    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member private Close(parent: string, child: string, times: int) =
        let result = Array.zeroCreate<char> (Solution.Capacity(parent.Length, child.Length, times))
        let mutable start = Solution.Append(result, 0, parent)
        let mutable i = 0
        while i < times do
            start <- Solution.Append(result, start, child)
            i <- i + 1
        String(result)

    /// Restore a parent only when all nested repetitions have been expanded.
    member _.DecodeString(s: string) =
        let frames = Stack<struct (string * int)>()
        let mutable text = ""
        let mutable count = 0
        let mutable i = 0
        while i < s.Length do
            let c = s[i]
            if Char.IsAsciiDigit c then count <- Solution.AppendDigit(count, c)
            elif c = '[' then
                frames.Push(struct (text, count))
                text <- ""
                count <- 0
            elif c = ']' then
                let struct (parent, times) = frames.Pop()
                text <- Solution.Close(parent, text, times)
            else text <- text + Char.ToString(c)
            i <- i + 1
        text
