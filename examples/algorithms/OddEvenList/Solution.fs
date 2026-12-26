namespace LeetCode.OddEvenList

open System
open System.Collections.Generic

[<AllowNullLiteral>]
type ListNode =
    val mutable ``val``: int
    val mutable next: ListNode
    new(value, next) = { ``val`` = value; next = next }
    new(value) = ListNode(value, null)

/// LeetCode 328. Separate positions by alternating links, then join the two chains.
type Solution() =
    /// Keep the first even node so the completed odd chain can reconnect to it.
    member _.OddEvenList(head: ListNode) =
        if obj.ReferenceEquals(head, null) then null
        else
            let mutable odd = head
            let mutable even = head.next
            let firstEven = even
            while not (obj.ReferenceEquals((if obj.ReferenceEquals(even, null) then null else even.next), null)) do
                odd.next <- even.next
                odd <- odd.next
                even.next <- odd.next
                even <- even.next
            odd.next <- firstEven
            head
