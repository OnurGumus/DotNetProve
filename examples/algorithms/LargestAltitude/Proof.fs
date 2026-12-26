module LeetCode.LargestAltitude.Proof

open System.Diagnostics.Contracts
open System.Linq
open System.Runtime.CompilerServices

/// Boundary zero precedes the first gain. Each step moves to one new point.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let private heights (gain: int[]) =
    let h = Array.zeroCreate<int> (gain.Length + 1)
    let mutable i = 0
    while i < gain.Length do
        h[i+1] <- h[i] + gain[i]
        i <- i + 1
    h

/// Compare the running record with the maximum of all prefix sums.
[<Prove; NoThrow; NoOverflow>]
let HighestPoint (gain: int[]) =
    Prove.Assume(1 <= gain.Length && gain.Length <= 100)
    Prove.Assume(Contract.ForAll(0, gain.Length, fun i -> -100 <= gain[i] && gain[i] <= 100))
    Prove.Modifies(gain, 0, 0)
    let expected = Enumerable.Max(heights gain)
    Solution().LargestAltitude(gain) = expected
