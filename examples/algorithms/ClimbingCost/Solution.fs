namespace LeetCode.ClimbingCost

/// LeetCode 746. Pay for the stair you leave, including the final jump.
type Solution() =
    /// Only the two possible predecessors matter for the next landing.
#if PROOF
    // The proof observes a complete table, while the implementation stores just two costs.
    member _.MinCostClimbingStairs(cost: int[], best: int[]) =
#else
    member _.MinCostClimbingStairs(cost: int[]) =
#endif
        let mutable a = 0
        let mutable b = 0
        let mutable i = 2
        while i <= cost.Length do
#if PROOF
            Prove.Invariant(2 <= i && i <= cost.Length + 1)
            Prove.Invariant(a = best[i - 2] && b = best[i - 1])
            Prove.Decreases(int64 (cost.Length + 1 - i))
#endif
            let next = min (a + cost[i - 2]) (b + cost[i - 1])
            a <- b
            b <- next
            i <- i + 1
        b
