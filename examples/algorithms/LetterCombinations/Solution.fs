namespace LeetCode.LetterCombinations

open System
open System.Collections.Generic

/// LeetCode 17. Choose one letter per digit and backtrack at the next position.
type Solution() =
    /// Seven and nine are the two four-letter keys.
    static member internal Branches(digit: char) = if digit = '7' || digit = '9' then 4 else 3

    /// Index the alphabet, allowing one extra letter after seven.
    static member internal Letter(digit: char, choice: int) =
        char (int 'a' + 3 * (int digit - int '2') + (if digit > '7' then 1 else 0) + choice)

    /// Each recursive call owns the next slot. Completed strings cannot change on backtracking.
    member _.LetterCombinations(digits: string) : IList<string> =
        let words = ResizeArray<string>()
        let buffer = Array.zeroCreate<char> digits.Length
        let rec visit index =
            if index = digits.Length then words.Add(String(buffer))
            else
                let digit = digits[index]
                for i = 0 to Solution.Branches(digit) - 1 do
                    buffer[index] <- Solution.Letter(digit, i)
                    visit (index + 1)
        if digits.Length > 0 then visit 0
        words
