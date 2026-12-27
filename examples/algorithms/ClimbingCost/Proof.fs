module LeetCode.ClimbingCost.Proof

open System
open System.Diagnostics.Contracts

/// The optimum at each landing is the cheaper of its two possible last jumps.
[<Prove; NoThrow; NoOverflow>]
let LastJump (cost: int[]) (best: int[]) =
    Prove.Assume(2 <= cost.Length && cost.Length <= 1000)
    Prove.Assume(Contract.ForAll(0, cost.Length, fun i -> 0 <= cost[i] && cost[i] <= 999))
    Prove.Assume(best.Length = cost.Length + 1 && best[0] = 0 && best[1] = 0)
    Prove.Assume(Contract.ForAll(0, best.Length, fun i -> 0 <= best[i] && best[i] <= 999000))
    Prove.Assume(Contract.ForAll(2, best.Length, fun i -> best[i] = Math.Min(best[i - 1] + cost[i - 1], best[i - 2] + cost[i - 2])))
    Solution().MinCostClimbingStairs(cost, best) = best[cost.Length]
