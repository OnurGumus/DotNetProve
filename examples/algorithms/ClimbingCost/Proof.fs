module LeetCode.ClimbingCost.Proof

open System.Diagnostics.Contracts

// A cheapest arrival beats or ties both legal jumps and pays for one of them.
let inline private cheapest (paid: int) one two =
    paid <= one && paid <= two && (paid = one || paid = two)

[<Prove; NoThrow; NoOverflow>]
let LastJump (cost: int[]) (best: int[]) (paid: bool[]) =
    Prove.Assume(Prove.LengthBetween(cost, 2, 1000))
    Prove.Assume(Prove.AllBetween(cost, 0, 999))
    Prove.Assume(best.Length = cost.Length + 1 && best[0] = 0 && best[1] = 0)
    Prove.Assume(Prove.AllBetween(best, 0, 999000))
    Prove.Assume(Contract.ForAll(2, best.Length, fun i ->
        cheapest best[i] (best[i - 1] + cost[i - 1]) (best[i - 2] + cost[i - 2])))
    // A legal path can skip one stair, never two in a row.
    Prove.Assume(paid.Length = cost.Length)
    Prove.Assume(Contract.ForAll(1, paid.Length, fun i -> paid[i - 1] || paid[i]))
    Prove.ReadOnly(cost)
    let answer = Solution().MinCostClimbingStairs(cost)
    Contract.Assert((answer = best[cost.Length]))

    let mutable total = 0
    let mutable i = 0
    while i < cost.Length do
        Prove.Invariant(0 <= total && total <= 999 * i)
        Prove.Invariant(best[i] <= total)
        Prove.Invariant(i = cost.Length || i = 0 || not paid[i - 1] || best[i + 1] <= total)
        if paid[i] then total <- total + cost[i]
        i <- i + 1
    answer <= total
