module LeetCode.EvaluateDivision.Proof

open System

/// Only known, distinct variables require path search. A missing self-query still fails.
[<Prove; NoThrow; NoOverflow>]
let MissingBeforeIdentity (known: bool) (same: bool) =

    (Solution.Initial(known, same) = -1) = (known = false) &&
        (Solution.Initial(known, same) = 1) = (known && same) &&
        (Solution.Initial(known, same) = 0) = (known && same = false)
