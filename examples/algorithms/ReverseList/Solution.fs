namespace LeetCode.ReverseList

/// A link is identified by its node, even when two payloads are equal.
[<AllowNullLiteral>]
type ListNode =
    val mutable ``val``: int
    val mutable next: ListNode
    new(value, next) = { ``val`` = value; next = next }
    new(value) = ListNode(value, null)

type Solution() =
    /// Save the unread suffix before turning the current link around.
    member _.ReverseList(head: ListNode) =
        let mutable current = head
        let mutable previous: ListNode = null
        while not (obj.ReferenceEquals(current, null)) do
            let next = current.next
            current.next <- previous
            previous <- current
            current <- next
        previous
