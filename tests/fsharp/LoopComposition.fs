module LoopComposition

open System.Collections.Generic
open System.Diagnostics.Contracts

let push (items: Stack<int>) (input: int[]) limit =
    let mutable i = 0
    while i < input.Length do
        items.Push(input[i])
        if items.Count > limit then items.Pop() |> ignore
        i <- i + 1

let pop (items: Stack<int>) =
    let output = Array.zeroCreate<int> items.Count
    let mutable j = 0
    while items.Count > 0 do
        output[j] <- items.Pop()
        j <- j + 1
    output

[<Prove; NoThrow; NoOverflow>]
let limitedHelpers (input: int[]) limit =
    let items = Stack<int>()
    push items input limit
    let output = pop items
    let n = if limit < 0 then 0 elif limit < input.Length then limit else input.Length
    items.Count = 0 && output.Length = n &&
        Contract.ForAll(0, n, fun i -> output[i] = input[n - 1 - i])

let snapshot (input: int[]) =
    let items = Queue<int>()
    let mutable i = 0
    while i < input.Length do
        items.Enqueue(input[i])
        i <- i + 1
    let mutable j = 0
    while j < input.Length do
        input[j] <- 0
        j <- j + 1
    let output = Array.zeroCreate<int> items.Count
    let mutable k = 0
    while k < output.Length do
        output[k] <- items.Dequeue()
        k <- k + 1
    output

[<Prove; NoThrow; NoOverflow>]
let savedValues (input: int[]) index =
    Prove.Assume(0 <= index && index < input.Length)
    let before = input[index]
    let output = snapshot input
    input[index] = 0 && output.Length = input.Length && output[index] = before
