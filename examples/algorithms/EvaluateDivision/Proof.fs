module LeetCode.EvaluateDivision.Proof

open System
open System.Collections.Generic

/// Every query agrees with the exact product on a consistent weighted graph.
[<Prove; NoThrow; NoOverflow>]
let AllRatios (equations: IList<IList<string>>) (values: double[]) (queries: IList<IList<string>>) =
    Prove.Assume(Prove.ConsistentWeights(equations, values, queries, 20, 20, 20))
    System.Linq.Enumerable.SequenceEqual(Solution().CalcEquation(equations, values, queries),
                                         Prove.RelativeWeights(equations, values, queries))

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
