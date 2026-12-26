namespace LeetCode.KidsWithCandies

open System.Collections.Generic
open System.Linq

/// Compare every child against the same original maximum. Ties qualify.
type Solution() =
    /// Each child gets a separate hypothetical turn with all the extra candies.
    member _.KidsWithCandies(candies: int[], extra: int) : IList<bool> =
        let most = Enumerable.Max(candies)
        let result = Array.zeroCreate<bool> candies.Length
        let mutable i = 0
        while i < candies.Length do
            result[i] <- candies[i] + extra >= most
            i <- i + 1
        result
