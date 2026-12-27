module LeetCode.EditDistance.Proof

/// Equal characters need no edit. Otherwise pay once for insertion, deletion or replacement.
[<Prove; NoThrow; NoOverflow>]
let CheapestEdit (diagonal: int) (left: int) (above: int) (same: bool) =
    Prove.Assume(0 <= diagonal && diagonal <= 500)
    Prove.Assume(0 <= left && left <= 500)
    Prove.Assume(0 <= above && above <= 500)
    let value = Solution.Cell(diagonal, left, above, same)
    if same then value = diagonal
    else value <= left + 1 && value <= above + 1 && value <= diagonal + 1 && (value = left + 1 || value = above + 1 || value = diagonal + 1)
