module PriorityLoops

open System.Collections.Generic
open System.Diagnostics.Contracts

let nextJob (deadlines: int[]) =
    let jobs = PriorityQueue<int, int>()
    let mutable i = 0
    while i < deadlines.Length do
        jobs.Enqueue(i, deadlines[i])
        i <- i + 1
    if jobs.Count = 0 then -1 else jobs.Dequeue()

[<Prove; NoThrow; NoOverflow>]
let earliestJob (deadlines: int[]) =
    let job = nextJob deadlines
    if deadlines.Length = 0 then job = -1
    else
        0 <= job && job < deadlines.Length &&
        Contract.ForAll(0, deadlines.Length, fun i -> deadlines[job] <= deadlines[i])

[<Prove; NoThrow>]
let unsignedDeadlines (deadlines: uint64[]) (k: int) =
    Prove.Assume(0 <= k && k < deadlines.Length)
    let jobs = PriorityQueue<int, uint64>()
    let mutable i = 0
    while i < deadlines.Length do
        jobs.Enqueue(i, deadlines[i])
        i <- i + 1
    let first = jobs.Peek()
    deadlines[first] <= deadlines[k]
