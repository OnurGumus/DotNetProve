module LeetCode.LowestCommonAncestor.Proof

open System

/// The combined mask is complete exactly when both target identities occur somewhere below or here.
[<Prove; NoThrow; NoOverflow>]
let BothTargets (left: int) (right: int) (here: int) =
    Prove.Assume(0 <= left && left <= 3 && 0 <= right && right <= 3 && 0 <= here && here <= 2)
    (Solution.Merge(left, right, here) = 3) =
        ((left = 1 || left = 3 || right = 1 || right = 3 || here = 1) &&
         (left >= 2 || right >= 2 || here = 2))

/// When both children returned without a winner, preserve each target and identify the lowest split.
[<Prove; NoThrow; NoOverflow>]
let PostorderSplit (left: int) (right: int) (isP: bool) (isQ: bool) =
    Prove.Assume(0 <= left && left < 3 && 0 <= right && right < 3)
    Prove.Assume(not isP || not isQ)
    let here = Solution.LocalMask(isP, isQ)
    let mask = Solution.Merge(left, right, here)
    let containsP = isP || left = 1 || right = 1
    let containsQ = isQ || left = 2 || right = 2
    mask = (if containsP then 1 else 0) + (if containsQ then 2 else 0) &&
        ((mask = 3) = ((isP && containsQ) || (isQ && containsP) ||
            (left = 1 && right = 2) || (left = 2 && right = 1)))
