module LeetCode.CombinationSum.Proof

/// The guard rejects only when too few distinct digits remain or the next digit exceeds the budget.
[<Prove; NoThrow; NoOverflow>]
let SafePruning (first: int) (left: int) (sum: int) =
    Prove.Assume(1 <= first && first <= 10)
    Prove.Assume(1 <= left && left <= 9)
    Prove.Assume(0 <= sum && sum <= 60)
    Solution.CanStart(first, left, sum) = (9 - first + 1 >= left && sum - first >= 0)

/// Any feasible next choice is reached before the guard can stop the ascending scan.
[<Prove; NoThrow; NoOverflow>]
let FeasibleChoice (first: int) (digit: int) (choice: int) (left: int) (sum: int) =
    Prove.Assume(1 <= first && first <= digit && digit <= choice && choice <= 9)
    Prove.Assume(1 <= left && left <= 9 && left - 1 <= 9 - choice)
    Prove.Assume(choice <= sum && sum <= 60)
    Solution.CanStart(digit, left, sum) && sum - choice >= 0 && 10 - (choice + 1) >= left - 1

/// Backtracking can overwrite any slot without changing any position in an emitted row.
[<Prove; NoThrow; NoOverflow>]
let IndependentRow (digits: int[]) (slot: int) (index: int) (replacement: int) =
    Prove.Assume(2 <= digits.Length && digits.Length <= 9)
    Prove.Assume(0 <= slot && slot < digits.Length && 0 <= index && index < digits.Length)
    let before = digits[index]
    let copy = Solution.Snapshot(digits)
    digits[slot] <- replacement
    copy.Length = digits.Length && copy[index] = before

[<Prove; NoThrow; NoOverflow>]
let AllSubsets (k: int) (n: int) =
    Prove.Assume(Prove.DigitSumInput(k, n))
    Prove.DigitSubsets(k, n, Solution().CombinationSum3(k, n))
