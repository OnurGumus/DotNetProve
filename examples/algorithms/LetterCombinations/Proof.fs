module LeetCode.LetterCombinations.Proof

/// The loop visits exactly three or four choices for each legal digit.
[<Prove; NoThrow; NoOverflow>]
let KeyWidth (digit: char) =
    Prove.Assume('2' <= digit && digit <= '9')
    Solution.Branches(digit) = 3 + (if digit = '7' then 1 else 0) + (if digit = '9' then 1 else 0)
