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

// The comparison and the short-circuit false path join at a Boolean branch.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let private samePrefix (a: int[]) (b: int[]) =
    let mutable cursor = 0
    while cursor < a.Length && a[cursor] = b[cursor] do
        cursor <- cursor + 1
    cursor = a.Length

[<Prove; NoThrow; NoOverflow>]
let joinedComparison (a: int[]) (b: int[]) =
    Prove.Assume(a.Length = b.Length)
    samePrefix a b = System.Diagnostics.Contracts.Contract.ForAll(0, a.Length, fun i -> a[i] = b[i])

[<ProveFails("returns false")>]
let wrongJoinedComparison (a: int[]) (b: int[]) =
    Prove.Assume(a.Length = 200 && b.Length = 200 && a[0] = 0 && b[0] = 1)
    samePrefix a b

[<MethodImpl(MethodImplOptions.NoInlining)>]
let private firstClear (flags: bool[]) =
    let mutable i = 0
    while i < flags.Length && flags[i] do
        i <- i + 1
    i

[<Prove; NoThrow; NoOverflow>]
let flagPrefix (flags: bool[]) =
    let n = firstClear flags
    0 <= n && n <= flags.Length &&
        System.Diagnostics.Contracts.Contract.ForAll(0, n, fun i -> flags[i]) &&
        (n = flags.Length || not flags[n])
