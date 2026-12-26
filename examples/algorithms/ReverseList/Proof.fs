module LeetCode.ReverseList.Proof

open System.Linq

/// Reversing the snapshot checks identity and order, including an empty chain.
[<Prove; NoThrow>]
let ReversesNodes (head: ListNode) =
    Prove.Assume(Prove.Acyclic(head, nameof head.next))
    let before = Prove.Nodes(head)
    let result = Solution().ReverseList(head)
    Prove.SameNodes(result, before.Reverse())
