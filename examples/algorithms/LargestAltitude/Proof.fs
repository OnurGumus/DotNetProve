module LeetCode.LargestAltitude.Proof

open System.Diagnostics.Contracts

/// No point is higher, and some point reaches the result.
[<Prove; NoThrow; NoOverflow>]
let HighestPoint (gain: int[]) =
    Prove.Assume(1 <= gain.Length && gain.Length <= 100)
    Prove.Assume(Contract.ForAll(0, gain.Length, fun i -> -100 <= gain[i] && gain[i] <= 100))
    Prove.ReadOnly(gain)
    let heights = Prove.PrefixSums(gain)
    let result = Solution().LargestAltitude(gain)
    Contract.ForAll(0, heights.Length, fun k -> heights[k] <= result) &&
    Contract.Exists(0, heights.Length, fun k -> heights[k] = result)
