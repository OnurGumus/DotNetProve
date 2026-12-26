module LeetCode.ReorderRoutes.Proof

open System

/// Exactly one of keeping and reversing the road leaves its source at the child.
[<Prove; NoThrow; NoOverflow>]
let ForcedDirection (parent: int) (child: int) (source: int) (flips: int) =
    Prove.Assume(parent <> child && (source = parent || source = child))
    Prove.Assume(flips = 0 || flips = 1)
    (Solution.Cost(parent, source) = flips) =
        ((flips = 0 && source = child) || (flips = 1 && source = parent))
