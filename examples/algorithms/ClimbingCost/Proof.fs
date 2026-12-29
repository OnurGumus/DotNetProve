module LeetCode.ClimbingCost.Proof

open System
open System.Diagnostics.Contracts

/// The optimum at each landing is the cheaper of its two possible last jumps.
[<Prove; NoThrow; NoOverflow>]
let LastJump (cost: int[]) (best: int[]) =
    Prove.Assume(Prove.LengthBetween(cost, 2, 1000))
    Prove.Assume(Prove.AllBetween(cost, 0, 999))
    Prove.Assume(best.Length = cost.Length + 1 && best[0] = 0 && best[1] = 0)
    Prove.Assume(Prove.AllBetween(best, 0, 999000))
    Prove.Assume(Contract.ForAll(2, best.Length, fun i -> best[i] = Math.Min(best[i - 1] + cost[i - 1], best[i - 2] + cost[i - 2])))
    Solution().MinCostClimbingStairs(cost) = best[cost.Length]
