module LeetCode.GoodNodes.Proof

open System

/// The threshold dominates every ancestor and equals the current value exactly for good nodes.
[<Prove; NoThrow; NoOverflow>]
let AncestorThreshold (previous: int) (value: int) (ancestor: int) =
    Prove.Assume(ancestor <= previous)
    Solution.Peak(previous, value) >= ancestor &&
        (Solution.Peak(previous, value) = value) = (previous <= value) &&
        (previous <= value || Solution.Peak(previous, value) = previous)
