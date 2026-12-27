module LeetCode.EvaluateDivision.Proof

open System
open System.Collections.Generic

/// Only known, distinct variables require path search. A missing self-query still fails.
[<Prove; NoThrow; NoOverflow>]
let MissingBeforeIdentity (known: bool) (same: bool) =
    (Solution.Initial(known, same) = -1) = (known = false) &&
        (Solution.Initial(known, same) = 1) = (known && same) &&
        (Solution.Initial(known, same) = 0) = (known && same = false)

/// Use a fixed subnormal spacing and break halfway ties toward an even significand.
[<Prove; NoThrow; NoOverflow>]
let BinaryRounding (exponent: int) (comparison: int) (even: bool) =
    Prove.Assume(-23000 <= exponent && exponent <= 23000)
    let unit = Solution.UnitExponent(exponent)
    let up = Solution.RoundUp(comparison, even)
    (if exponent < -1022 then unit = -1074 else unit + 52 = exponent) &&
        (up = (comparison >= 0 && (not even || comparison <> 0)))

/// A newly reached endpoint is scheduled once, retaining every other discovered name.
[<Prove; NoThrow; NoOverflow>]
let FirstPath ([<DefaultComparer>] seen: HashSet<string>) (next: string) (other: string) =
    Prove.Assume(seen.Count <= 40)
    let known, before = seen.Contains(next), seen.Contains(other)
    let schedule = seen.Add(next)
    schedule <> known && seen.Contains(next) && not (seen.Add(next)) &&
        seen.Contains(other) = (before || other = next)
