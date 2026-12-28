module QueueStackLoops

open System.Collections.Generic

let latest (values: int[]) =
    let pending = Queue<int>()
    let mutable i = 0
    while i < values.Length do
        pending.Enqueue(values[i])
        if pending.Count > 1 then pending.Dequeue() |> ignore
        i <- i + 1
    if pending.Count = 0 then -1 else pending.Peek()

[<Prove; NoThrow; NoOverflow>]
let latestValue (values: int[]) =
    let result = latest values
    if values.Length = 0 then result = -1
    else result = values[values.Length - 1]

[<Prove; NoThrow; NoOverflow>]
let firstPair (values: uint64[]) =
    Prove.Assume(values.Length >= 2)
    let items = Stack<uint64>()
    let mutable i = 0
    while i < values.Length do
        items.Push(values[i])
        if items.Count > 2 then items.Pop() |> ignore
        i <- i + 1
    items.Count = 2 && items.Pop() = values[1] && items.Pop() = values[0]

[<Prove; NoThrow>]
let routeOrder (rush: bool) (id: int) =
    let express, regular = Queue<int>(), Queue<int>()
    (if rush then express else regular).Enqueue(id)
    if rush then regular.Count = 0 && express.Dequeue() = id
    else express.Count = 0 && regular.Dequeue() = id

[<Prove; NoThrow>]
let selectStack (undo: bool) (id: int) =
    let history, future = Stack<int>(), Stack<int>()
    let target = if undo then history else future
    target.Push(id)
    (if undo then history else future).Pop() = id &&
        history.Count = 0 && future.Count = 0

[<Prove; NoThrow; NoOverflow>]
let dispatchIndices (codes: string) =
    let rush, regular = Queue<int>(), Queue<int>()
    for i in 0 .. codes.Length - 1 do
        (if codes[i] = 'X' then rush else regular).Enqueue(i)
    rush.Count + regular.Count = codes.Length &&
        (codes.Length = 0 || (if codes[0] = 'X' then rush else regular).Peek() = 0) &&
        (rush.Count = 0 ||
            (let first = rush.Dequeue()
             codes[first] = 'X' && (rush.Count = 0 || rush.Peek() > first)))

[<Prove; NoThrow; NoOverflow>]
let splitFlags (flags: bool[]) =
    let yes, no = Queue<int>(), Queue<int>()
    let mutable i = 0
    while i < flags.Length do
        (if flags[i] then yes else no).Enqueue(i)
        i <- i + 1
    yes.Count + no.Count = flags.Length &&
        (yes.Count = 0 || flags[yes.Peek()]) &&
        (no.Count = 0 || not flags[no.Peek()])
