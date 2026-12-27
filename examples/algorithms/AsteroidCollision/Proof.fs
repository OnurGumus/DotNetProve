module LeetCode.AsteroidCollision.Proof

open System

/// The sign selects the larger magnitude. Equal magnitudes give neither survivor.
[<Prove; NoThrow; NoOverflow>]
let CollisionOutcome (left: int) (right: int) =
    Prove.Assume(1 <= left && left <= 1000)
    Prove.Assume(-1000 <= right && right <= -1)
    (Solution.Duel(left, right) > 0) = (left > -right) &&
        (Solution.Duel(left, right) < 0) = (left < -right)

/// The only new boundary after a pop is the exposed predecessor and the surviving arrival.
[<Prove; NoThrow; NoOverflow>]
let ExposedPair (previous: int) (top: int) (rock: int) =
    Prove.Assume(-1000 <= previous && previous <= 1000 && previous <> 0)
    Prove.Assume(-1000 <= top && top <= 1000 && top <> 0)
    Prove.Assume(-1000 <= rock && rock <= 1000 && rock <> 0)
    Prove.Assume(previous < 0 || top > 0)
    let fight = Solution.Collides(top, rock)
    let outcome = Solution.Duel(top, rock)
    let pop = fight && outcome <= 0
    let alive = not fight || outcome < 0
    let repeat = pop && alive && Solution.Collides(previous, rock)
    (pop = (top > 0 && top <= -rock)) &&
        (alive = (rock > 0 || top < -rock)) &&
        (repeat = (previous > 0 && top < -rock)) &&
        (pop || not alive || top < 0 || rock > 0)
