namespace LeetCode.SmallestInfiniteSet

open System
open System.Collections.Generic

/// LeetCode 2336. Represent the set by the numbers that have been removed.
type SmallestInfiniteSet() =
    // The first 1,001 values cannot all disappear during 1,000 calls.
    let missing = Array.zeroCreate<bool> 1001
#if PROOF
    member internal _.Missing = missing
#endif

    /// Return the first available slot, or the length if every slot is absent.
    static member internal First(removed: bool[]) =
        let mutable i = 0
        while i < removed.Length && removed[i] do
#if PROOF
            Prove.Invariant(0 <= i && i <= removed.Length)
            Prove.Invariant(System.Diagnostics.Contracts.Contract.ForAll(0, i, fun j -> removed[j]))
            Prove.Decreases(int64 (removed.Length - i))
#endif
            i <- i + 1
        i

    /// A slot is one smaller than its represented number.
    member _.PopSmallest() =
        let i = SmallestInfiniteSet.First missing
        missing[i] <- true
        i + 1

    /// Restoring the same number twice still makes only one copy available.
    member _.AddBack(num: int) = missing[num - 1] <- false
