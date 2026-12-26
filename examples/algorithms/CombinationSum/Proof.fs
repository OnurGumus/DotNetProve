module LeetCode.CombinationSum.Proof

/// The guard rejects only when too few distinct digits remain or the next digit exceeds the budget.
[<Prove; NoThrow; NoOverflow>]
let SafePruning (first: int) (left: int) (sum: int) =
    Prove.Assume(1 <= first && first <= 10)
    Prove.Assume(1 <= left && left <= 9)
    Prove.Assume(0 <= sum && sum <= 60)
    Solution.CanStart(first, left, sum) = (9 - first + 1 >= left && sum - first >= 0)
