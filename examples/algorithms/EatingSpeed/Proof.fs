module LeetCode.EatingSpeed.Proof

/// Subtracting one handles exact multiples and charges at least one hour per positive pile.
[<Prove; NoThrow; NoOverflow>]
let WholeHours (pile: int) (speed: int) =
    Prove.Assume(1 <= pile && pile <= 1000000000)
    Prove.Assume(1 <= speed && speed <= 1000000000)
    let hours = Solution.Hours(pile, speed)
    1 <= hours && hours <= pile &&
        ((hours = 1) = (pile <= speed)) &&
        (speed <> 1 || hours = pile) &&
        hours = (pile - 1) / speed + 1
