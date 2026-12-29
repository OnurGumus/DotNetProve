module LeetCode.KidsWithCandies.Proof

open System.Diagnostics.Contracts

/// Select any child and compare the new total with every original total.
[<Prove; NoThrow; NoOverflow>]
let EveryChild (candies: int[]) (extra: int) (child: int) =
    Prove.Assume(Prove.LengthBetween(candies, 2, 100))
    Prove.Assume(Prove.AllBetween(candies, 1, 100))
    Prove.Assume(1 <= extra && extra <= 50)
    Prove.Assume(0 <= child && child < candies.Length)
    Prove.ReadOnly(candies)
    let result = Solution().KidsWithCandies(candies, extra)
    result.Count = candies.Length &&
    result[child] = Contract.ForAll(0, candies.Length, fun i -> candies[child] + extra >= candies[i])
