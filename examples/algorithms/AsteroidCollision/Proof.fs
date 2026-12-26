module LeetCode.AsteroidCollision.Proof

open System

/// The sign selects the larger magnitude. Equal magnitudes give neither survivor.
[<Prove; NoThrow; NoOverflow>]
let CollisionOutcome (left: int) (right: int) =
    Prove.Assume(1 <= left && left <= 1000)
    Prove.Assume(-1000 <= right && right <= -1)
    (Solution.Duel(left, right) > 0) = (left > -right) &&
        (Solution.Duel(left, right) < 0) = (left < -right)
