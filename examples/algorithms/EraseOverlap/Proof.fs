module LeetCode.EraseOverlap.Proof

/// Replacing a retained interval by an earlier finish preserves every possible next choice.
[<Prove; NoThrow; NoOverflow>]
let EarlierFinish (start: int) (early: int) (late: int) =
    Prove.Assume(early <= late)
    Solution.Compatible(start, early) = (early <= start) && (not (Solution.Compatible(start, late)) || Solution.Compatible(start, early))
