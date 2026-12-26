module LeetCode.OddEvenList.Proof

open System.Linq

/// Odd positions have even zero-based indices. Both filters preserve the original order.
[<Prove; NoThrow>]
let StablePositions (head: ListNode) =
    Prove.Assume(Prove.Acyclic(head, nameof head.next))
    let nodes = Prove.Nodes(head)
    let odd = nodes.Where(fun _ i -> i % 2 = 0)
    let even = nodes.Where(fun _ i -> i % 2 = 1)
    Prove.SameNodes(Solution().OddEvenList(head), odd.Concat(even))
