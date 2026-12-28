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

let bestJob (scores: int[]) =
    let jobs = PriorityQueue<int, int>()
    let mutable i = 0
    while i < scores.Length do
        jobs.Enqueue(i, scores[i])
        if jobs.Count > 1 then jobs.Dequeue() |> ignore
        i <- i + 1
    if jobs.Count = 0 then -1 else jobs.Peek()

[<Prove; NoThrow; NoOverflow>]
let highestScore (scores: int[]) =
    let job = bestJob scores
    if scores.Length = 0 then job = -1
    else
        0 <= job && job < scores.Length &&
        Contract.ForAll(0, scores.Length, fun i -> scores[i] <= scores[job])

[<Prove; NoThrow; NoOverflow>]
let bestUnsigned (scores: uint64[]) =
    Prove.Assume(scores.Length > 0)
    let jobs = PriorityQueue<uint64, uint64>()
    let mutable i = 0
    while i < scores.Length do
        jobs.Enqueue(scores[i], scores[i])
        if jobs.Count > 1 then jobs.Dequeue() |> ignore
        i <- i + 1
    let best = jobs.Dequeue()
    Contract.ForAll(0, scores.Length, fun j -> scores[j] <= best) &&
    Contract.Exists(0, scores.Length, fun j -> scores[j] = best)

[<Prove; NoThrow; NoOverflow>]
let retainedRevenue (fees: int[]) (slots: int) =
    let jobs = PriorityQueue<int, int>()
    let mutable revenue = 0L
    let mutable i = 0
    while i < fees.Length do
        jobs.Enqueue(fees[i], fees[i])
        revenue <- revenue + int64 fees[i]
        if jobs.Count > slots then revenue <- revenue - int64 (jobs.Dequeue())
        i <- i + 1
    revenue = Prove.SumLargest(fees, fees.Length, slots)

[<Prove; NoThrow; NoOverflow>]
let bestJobFees (fees: int[]) (slots: int) =
    Prove.Assume(1 <= slots && slots <= fees.Length)
    let best = Prove.MaxOverSubsets(fees.Length, slots, fun jobs -> Prove.Sum(fees, jobs))
    best = Prove.SumLargest(fees, fees.Length, slots)

[<Prove; NoThrow; NoOverflow>]
let jointBonus () =
    let fees, bonuses = [| 9; 7; 7 |], [| -2; 5; 3 |]
    Prove.MaxOverSubsets(3, 2, fun jobs -> Prove.Sum(fees, jobs) + int64 (Prove.Min(bonuses, jobs))) = 17L

[<Prove; NoThrow; NoOverflow>]
let nextAppointment (deadlines: int[]) (start: int) (finish: int) (j: int) =
    Prove.Assume(0 <= start && start <= j && j < finish && finish <= deadlines.Length)
    let jobs = PriorityQueue<int, struct (int * int)>()
    let mutable i = start
    while i < finish do
        jobs.Enqueue(i, struct (deadlines[i], i))
        i <- i + 1
    let next = jobs.Peek()
    jobs.Dequeue() = next && jobs.Count = finish - start - 1 &&
        start <= next && next < finish &&
        (deadlines[next] < deadlines[j] || deadlines[next] = deadlines[j] && next <= j)

[<Prove; NoThrow; NoOverflow>]
let earlierOnTie () =
    let times = [| 4; 1; 5; 4 |]
    Prove.SumOfRemovedMinima(times, 2, fun before after -> before = 0 || after = 0) = 5L
