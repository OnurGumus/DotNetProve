module LeetCode.DeleteMiddle.Proof

open System.Linq

/// Joining the prefix to the suffix after the middle excludes exactly one node.
[<Prove; NoThrow>]
let RemovesExactlyMiddle (head: ListNode) =
    Prove.Assume(Prove.Acyclic(head, nameof head.next))
    let nodes = Prove.Nodes(head)
    let middle = nodes.Count() / 2
    let expected = nodes.Take(middle).Concat(nodes.Skip(middle).Skip(1))
    Prove.SameNodes(Solution().DeleteMiddle(head), expected)
