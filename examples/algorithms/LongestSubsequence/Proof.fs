module LeetCode.LongestSubsequence.Proof

/// Match equal last characters. Otherwise discard one endpoint and keep the longer subsequence.
[<Prove; NoThrow; NoOverflow>]
let BestSubsequence (diagonal: int) (left: int) (above: int) (same: bool) =
    Prove.Assume(0 <= diagonal && diagonal <= 1000)
    Prove.Assume(0 <= left && left <= 1000)
    Prove.Assume(0 <= above && above <= 1000)
    let value = Solution.Cell(diagonal, left, above, same)
    if same then value = diagonal + 1
    else value >= left && value >= above && (value = left || value = above)
