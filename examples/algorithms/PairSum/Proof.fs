module LeetCode.PairSum.Proof

open System
open System.Diagnostics.Contracts

/// The maximum bounds every twin sum and is attained by at least one pair.
[<Prove; NoThrow; NoOverflow>]
let TwinMaximum (values: int[]) =
    Prove.Assume(2 <= values.Length && values.Length <= 100000)
    Prove.Assume(Contract.ForAll(0, values.Length, fun i -> 1 <= values[i] && values[i] <= 100000))
    Prove.Modifies(values, 0, 0)
    let best = Solution.Maximum(values)
    Contract.ForAll(0, values.Length / 2, fun i -> int64 values[i] + int64 values[values.Length - 1 - i] <= int64 best) &&
        Contract.Exists(0, values.Length / 2, fun i -> int64 values[i] + int64 values[values.Length - 1 - i] = int64 best)

[<LoopProof("Maximum")>]
let MaximumLoop (values: int[]) (sums: int[]) (i: int) =
    Prove.Invariant(0 <= i && i <= sums.Length)
    Prove.Invariant(System.Diagnostics.Contracts.Contract.ForAll(0, i, fun j -> int64 sums[j] = int64 values[j] + int64 values[values.Length - 1 - j]))
    int64 (sums.Length - i)
