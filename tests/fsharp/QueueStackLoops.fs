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
