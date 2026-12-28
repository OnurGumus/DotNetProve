module QueueDrains

open System.Collections.Generic
open System.Diagnostics.Contracts

let copy (input: int[]) =
    let items = Queue<int>()
    let mutable i = 0
    while i < input.Length do
        items.Enqueue(input[i])
        i <- i + 1
    let output = Array.zeroCreate<int> items.Count
    let mutable j = 0
    while j < output.Length do
        output[j] <- items.Dequeue()
        j <- j + 1
    output

[<Prove; NoThrow; NoOverflow>]
let copiedValues (input: int[]) =
    let output = copy input
    output.Length = input.Length &&
        Contract.ForAll(0, output.Length, fun i -> output[i] = input[i])

let sorted (input: uint64[]) =
    let items = PriorityQueue<uint64, uint64>()
    let mutable i = 0
    while i < input.Length do
        items.Enqueue(input[i], input[i])
        i <- i + 1
    let output = Array.zeroCreate<uint64> items.Count
    let mutable j = 0
    while items.Count > 0 do
        output[j] <- items.Dequeue()
        j <- j + 1
    output

[<Prove; NoThrow; NoOverflow>]
let sortedValues (input: uint64[]) =
    let output = sorted input
    output.Length = input.Length &&
        Contract.ForAll(0, output.Length, fun i -> i = 0 || output[i - 1] <= output[i])
