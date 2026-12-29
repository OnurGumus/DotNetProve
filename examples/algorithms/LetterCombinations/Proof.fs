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

/// Read each row's ordinal as a mixed-radix number, last digit first.
[<Prove; NoThrow; NoOverflow>]
let EverySpelling () =
    let digits = Prove.EachString("23456789", 0, 4)
    let words = Solution().LetterCombinations(digits)
    let keys = "abc def ghi jkl mno pqrstuv wxyz"
    let mutable size = if digits.Length = 0 then 0 else 1
    for j = 0 to digits.Length - 1 do
        size <- size * (if keys[4 * (int digits[j] - int '2') + 3] = ' ' then 3 else 4)
    let mutable valid = words.Count = size
    for i = 0 to size - 1 do
        let word = words[i]
        valid <- valid && word.Length = digits.Length
        let mutable rank = i
        for j = digits.Length - 1 downto 0 do
            let start = 4 * (int digits[j] - int '2')
            let radix = if keys[start + 3] = ' ' then 3 else 4
            valid <- valid && word[j] = keys[start + rank % radix]
            rank <- rank / radix
    valid
