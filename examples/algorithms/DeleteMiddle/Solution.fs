namespace LeetCode.DeleteMiddle

open System
open System.Collections.Generic

[<AllowNullLiteral>]
type ListNode =
    val mutable ``val``: int
    val mutable next: ListNode
    new(value, next) = { ``val`` = value; next = next }
    new(value) = ListNode(value, null)

/// LeetCode 2095. Find the predecessor so deletion takes a single link change.
type Solution() =
    /// Bypass the later middle. Save two initial fast steps to stop one node earlier.
    member _.DeleteMiddle(head: ListNode) =
        if obj.ReferenceEquals(head, null) then null
        elif obj.ReferenceEquals(head.next, null) then null
        else
            let mutable slow = head
            let mutable fast = head.next.next
            while not (obj.ReferenceEquals((if obj.ReferenceEquals(fast, null) then null else fast.next), null)) do
                slow <- slow.next
                fast <- fast.next.next
            slow.next <- slow.next.next
            head
