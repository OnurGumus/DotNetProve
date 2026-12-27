namespace LeetCode.LetterCombinations

open System
open System.Collections.Generic

/// LeetCode 17. Choose one letter per digit and backtrack at the next position.
type Solution() =
    /// Seven and nine are the two four-letter keys.
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member internal Branches(digit: char) = if digit = '7' || digit = '9' then 4 else 3

    /// Index the alphabet, allowing one extra letter after seven.
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member internal Letter(digit: char, choice: int) =
        char (int 'a' + 3 * (int digit - int '2') + (if digit > '7' then 1 else 0) + choice)

    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member internal Visit(digits: string, buffer: char[], words: ResizeArray<string>, index: int) : unit =
        if index = digits.Length then words.Add(String(buffer))
        else
            let digit = digits[index]
            let mutable i = 0
            while i < Solution.Branches(digit) do
                buffer[index] <- Solution.Letter(digit, i)
                Solution.Visit(digits, buffer, words, index + 1)
                i <- i + 1

    /// Each recursive call owns the next slot. Completed strings cannot change on backtracking.
    member _.LetterCombinations(digits: string) : IList<string> =
        let words = ResizeArray<string>()
        if digits.Length <> 0 then Solution.Visit(digits, Array.zeroCreate<char> digits.Length, words, 0)
        words
