namespace LeetCode.ReverseWords

open System

/// Scan right to left, copying a complete word forward each time its start is reached.
type Solution() =
    /// Reserving an extra slot lets each copy append a space. Omit the last space when returning.
    member _.ReverseWords(s: string) =
        let buffer = Array.zeroCreate<char> (s.Length + 1)
        let mutable written = 0
        let mutable stop = s.Length
        let mutable i = s.Length
        while i > 0 do
            i <- i - 1
            if s[i] = ' ' then stop <- i
            elif i = 0 || s[i-1] = ' ' then
                let length = stop - i
                s.AsSpan(i, length).CopyTo(buffer.AsSpan(written))
                written <- written + length
                buffer[written] <- ' '
                written <- written + 1
                stop <- i
        String(buffer, 0, written - 1)
