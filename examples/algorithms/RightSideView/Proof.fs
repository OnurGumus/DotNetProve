module LeetCode.RightSideView.Proof

open System

/// The last position qualifies and no qualifying position has a neighbor farther right.
[<Prove; NoThrow; NoOverflow>]
let RightmostPosition (index: int) (width: int) (other: int) =
    Prove.Assume(0 <= index && index < width && width <= 100)
    Prove.Assume(0 <= other && other < width)
    Solution.Visible(width - 1, width) &&
        (Solution.Visible(index, width) = false || index >= other)

/// Popping a parent and appending its children keeps the two queue segments disjoint.
[<Prove; NoThrow; NoOverflow>]
let LevelBoundary (width: int) (index: int) (children: int) (added: int) (position: int) =
    Prove.Assume(0 <= index && index < width && width <= 100)
    Prove.Assume(0 <= children && children <= 2 * index && 0 <= added && added <= 2)
    Prove.Assume(0 <= position && position < width - index + children)
    let current = width - index
    let length = current - 1 + children + added
    let last = Solution.Visible(index, width)
    last = (length = children + added) &&
        (position = 0 || ((position - 1 < current - 1) = (position < current))) &&
        length >= children + added && (last || length > children + added)
