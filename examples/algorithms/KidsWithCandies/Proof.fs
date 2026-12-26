module LeetCode.KidsWithCandies.Proof

open System.Diagnostics.Contracts

/// Select any child and compare the new total with every original total.
[<Prove; NoThrow; NoOverflow>]
let EveryChild (candies: int[]) (extra: int) (child: int) =
    Prove.Assume(2 <= candies.Length && candies.Length <= 100)
    Prove.Assume(Contract.ForAll(0, candies.Length, fun i -> 1 <= candies[i] && candies[i] <= 100))
    Prove.Assume(1 <= extra && extra <= 50)
    Prove.Assume(0 <= child && child < candies.Length)
    Prove.Modifies(candies, 0, 0)
    let result = Solution().KidsWithCandies(candies, extra)
    result.Count = candies.Length &&
    result[child] = Contract.ForAll(0, candies.Length, fun i -> candies[child] + extra >= candies[i])
