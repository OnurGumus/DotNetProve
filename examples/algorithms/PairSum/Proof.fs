module LeetCode.PairSum.Proof

open System
open System.Diagnostics.Contracts

[<ProofProjection; System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let private FromChain (values: int[]) =
    Solution().PairSum(Prove.ChainWithValues<ListNode>(values, "next", "val"))

[<Prove; NoThrow; NoOverflow>]
let SnapshotInOrder (head: ListNode) =
    Prove.Assume(Prove.Acyclic(head, nameof head.next))
    Prove.Assume(System.Linq.Enumerable.LongCount(Prove.Nodes(head)) <= 100000L)
    Prove.SameValues(head, nameof head.``val``, Solution.Snapshot(head))

/// The maximum bounds every twin sum and is attained by at least one pair.
[<Prove; NoThrow; NoOverflow>]
let TwinMaximum (values: int[]) =
    Prove.Assume(2 <= values.Length && values.Length <= 100000)
    Prove.Assume(Contract.ForAll(0, values.Length, fun i -> 1 <= values[i] && values[i] <= 100000))
    Prove.Modifies(values, 0, 0)
    let best = FromChain(values)
    Contract.ForAll(0, values.Length / 2, fun i -> int64 values[i] + int64 values[values.Length - 1 - i] <= int64 best) &&
        Contract.Exists(0, values.Length / 2, fun i -> int64 values[i] + int64 values[values.Length - 1 - i] = int64 best)
