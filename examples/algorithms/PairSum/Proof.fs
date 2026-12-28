module LeetCode.PairSum.Proof

open System
open System.Diagnostics.Contracts

// Every finite input list is represented by its values in order.
let private chain (values: int[]) =
    let mutable head: ListNode = null
    let mutable i = values.Length - 1
    while i >= 0 do
        head <- ListNode(values[i], head)
        i <- i - 1
    head

/// The maximum bounds every twin sum and is attained by at least one pair.
[<Prove; NoThrow; NoOverflow>]
let TwinMaximum (values: int[]) =
    Prove.Assume(2 <= values.Length && values.Length <= 100000)
    Prove.Assume(Contract.ForAll(0, values.Length, fun i -> 1 <= values[i] && values[i] <= 100000))
    Prove.Modifies(values, 0, 0)
    let best = Solution().PairSum(chain values)
    Contract.ForAll(0, values.Length / 2, fun i -> int64 values[i] + int64 values[values.Length - 1 - i] <= int64 best) &&
        Contract.Exists(0, values.Length / 2, fun i -> int64 values[i] + int64 values[values.Length - 1 - i] = int64 best)
