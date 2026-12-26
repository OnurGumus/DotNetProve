module LeetCode.UniqueOccurrences.Proof

open System
open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

/// Count each value independently, including the two extreme values.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let private frequencies (input: int[]) =
    let counts = Array.zeroCreate<int> 2001
    let mutable i = 0
    while i < counts.Length do
        counts[i] <- input.AsSpan().Count(-1000 + i)
        i <- i + 1
    counts

/// A positive frequency must differ from every earlier frequency.
[<Prove; NoThrow; NoOverflow>]
let DistinctFrequencies (arr: int[]) =
    Prove.Assume(1 <= arr.Length && arr.Length <= 1000)
    Prove.Assume(Contract.ForAll(0, arr.Length, fun i -> -1000 <= arr[i] && arr[i] <= 1000))
    Prove.Modifies(arr, 0, 0)
    let counts = frequencies arr
    let result = Solution().UniqueOccurrences(arr)
    let distinct =
        Contract.ForAll(0, counts.Length, fun i ->
            counts[i] = 0 || Contract.ForAll(0, i, fun j -> counts[j] <> counts[i]))
    result = distinct
