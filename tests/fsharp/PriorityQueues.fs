module PriorityQueues

open System.Collections.Generic

[<Prove; NoThrow>]
let schedule (first: int) (second: int) =
    let jobs = PriorityQueue<int, int>()
    jobs.Enqueue(1, first)
    jobs.Enqueue(2, second)
    let next = jobs.Peek()
    jobs.Dequeue() = next && jobs.Count = 1 &&
        (first = second || next = (if first < second then 1 else 2))

[<Prove; NoThrow>]
let priorities (x: int64) (y: int64) =
    let jobs = PriorityQueue<int, int64>()
    jobs.Enqueue(3, x)
    jobs.Enqueue(3, y)
    let mutable item = 0
    let mutable key = 0L
    jobs.TryDequeue(&item, &key) && item = 3 && key = min x y && jobs.Count = 1
