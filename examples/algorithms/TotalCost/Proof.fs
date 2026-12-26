module LeetCode.TotalCost.Proof

open System

/// For disjoint ordered sides the cheaper head wins and the earlier index resolves equal costs.
[<Prove; NoThrow; NoOverflow>]
let EarlierWorker (left: int) (right: int) (i: int) (j: int) =
    Prove.Assume(0 <= i && i < j && j < 100000)
    Prove.Assume(1 <= left && left <= 100000 && 1 <= right && right <= 100000)
    Solution.PickLeft(left, right) = (left < right || left = right && i < j)
