module LeetCode.RightSideView.Proof

open System

/// The last position qualifies and no qualifying position has a neighbor farther right.
[<Prove; NoThrow; NoOverflow>]
let RightmostPosition (index: int) (width: int) (other: int) =
    Prove.Assume(0 <= index && index < width && width <= 100)
    Prove.Assume(0 <= other && other < width)
    Solution.Visible(width - 1, width) &&
        (Solution.Visible(index, width) = false || index >= other)
