namespace LeetCode.PairSum

open System
open System.Collections.Generic

[<AllowNullLiteral>]
type ListNode =
    val mutable ``val``: int
    val mutable next: ListNode
    new(value, next) = { ``val`` = value; next = next }
    new(value) = ListNode(value, null)

/// LeetCode 2130. Read opposite positions from a snapshot of the values.
type Solution() =
    /// Pair each left index with its reflection in the final index.
    static member internal Maximum(values: int[]) =
        let sums = Array.zeroCreate<int> (values.Length / 2)
        let mutable i = 0
        while i < sums.Length do
#if PROOF
            Prove.Invariant(System.Diagnostics.Contracts.Contract.ForAll(0, i, fun j -> int64 sums[j] = int64 values[j] + int64 values[values.Length - 1 - j]))
#endif
            sums[i] <- values[i] + values[values.Length - 1 - i]
            i <- i + 1
        System.Linq.Enumerable.Max(sums)

    /// Preserve the original links and scan a contiguous copy of their values.
    static member internal Snapshot(head: ListNode) =
        let values = ResizeArray<int>()
        let mutable p = head
        while not (obj.ReferenceEquals(p, null)) do
            values.Add p.``val``
            p <- p.next
        values.ToArray()

    member _.PairSum(head: ListNode) =
        Solution.Maximum(Solution.Snapshot(head))
