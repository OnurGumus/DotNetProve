module LeetCode.LetterCombinations.Proof

/// The loop visits exactly three or four choices for each legal digit.
[<Prove; NoThrow; NoOverflow>]
let KeyWidth (digit: char) =
    Prove.Assume('2' <= digit && digit <= '9')
    Solution.Branches(digit) = 3 + (if digit = '7' then 1 else 0) + (if digit = '9' then 1 else 0)

/// Every loop index selects the corresponding letter on the printed keypad.
[<Prove; NoThrow; NoOverflow>]
let KeyMapping (digit: char) (choice: int) =
    Prove.Assume('2' <= digit && digit <= '9')
    Prove.Assume(0 <= choice && choice < Solution.Branches(digit))
    let first = int (Solution.Letter(digit, choice)) - choice
    (digit <> '2' || first = int 'a') &&
        (digit <> '3' || first = int 'd') &&
        (digit <> '4' || first = int 'g') &&
        (digit <> '5' || first = int 'j') &&
        (digit <> '6' || first = int 'm') &&
        (digit <> '7' || first = int 'p') &&
        (digit <> '8' || first = int 't') &&
        (digit <> '9' || first = int 'w')

[<Prove; NoThrow; NoOverflow>]
let AllSpellings (digits: string) =
    Prove.Assume(Prove.KeypadDigits(digits))
    Prove.KeypadWords(digits, Solution().LetterCombinations(digits))
