namespace LeetCode.ClimbingCost

/// LeetCode 746. Pay for the stair you leave, including the final jump.
type Solution() =
    /// Only the two possible predecessors matter for the next landing.
    member _.MinCostClimbingStairs(cost: int[]) =
        let mutable a = 0
        let mutable b = 0
        let mutable i = 2
        while i <= cost.Length do
            let next = min (a + cost[i - 2]) (b + cost[i - 1])
            a <- b
            b <- next
            i <- i + 1
        b
