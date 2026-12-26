module ScanIdentity

open System.Linq
open System.Runtime.CompilerServices

[<AllowNullLiteral>]
type Node() =
    [<DefaultValue>]
    val mutable Next: Node

// A merge point at the null test can be an actual nop branch target.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let private middle (head: Node) =
    let mutable slow = head
    let mutable fast = head
    while not (obj.ReferenceEquals((if obj.ReferenceEquals(fast, null) then null else fast.Next), null)) do
        slow <- slow.Next
        fast <- fast.Next.Next
    slow

[<Prove; NoThrow>]
let middleIdentity (head: Node) =
    Prove.Assume(Prove.Acyclic(head, nameof head.Next))
    let nodes = Prove.Nodes(head)
    obj.ReferenceEquals(middle head, nodes.ElementAtOrDefault(nodes.Count() / 2))

[<ProveFails("wrong node identity")>]
let wrongMiddleIdentity (head: Node) =
    Prove.Assume(Prove.Acyclic(head, nameof head.Next))
    let nodes = Prove.Nodes(head)
    obj.ReferenceEquals(nodes.ElementAtOrDefault((nodes.Count() - 1) / 2), middle head)

[<MethodImpl(MethodImplOptions.NoInlining)>]
let private countHigher (values: int[]) limit =
    let mutable count = 0
    let mutable i = 0
    while i < values.Length do
        if values[i] > limit then count <- count + 1
        i <- i + 1
    count

[<Prove; NoThrow; NoOverflow>]
let strictThreshold (values: int[]) (limit: int) =
    countHigher values limit = values.Count(fun x -> x > limit)

[<ProveFails("returns false")>]
let wrongThreshold (values: int[]) (limit: int) =
    Prove.Assume((limit = 0))
    countHigher values limit = values.Count(fun x -> x >= limit)
