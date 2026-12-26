module ListPartitions

open System.Runtime.CompilerServices

[<Struct>]
type Interval = { Start: int64; Length: int64 }

// A helper can leave the buffer empty, populate either slot first,
// or append both. The caller reads each stored value back by index.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let emit (out: ResizeArray<Interval>) (origin: int64) (size: int64) (stride: int64) (steps: int) =
    let used = int64 steps * stride
    if used > 0L then out.Add { Start = origin; Length = used }
    if size > used then out.Add { Start = origin + used; Length = size - used }

[<Prove>]
let coverPoint (origin: int64) (size: int64) (stride: int64) (steps: int) (x: int64) =
    Prove.Assume(0L <= origin && origin <= 100000L && 0L <= stride && stride <= size && size <= 100000L)
    Prove.Assume((steps = 1))
    let out = ResizeArray<Interval>()
    emit out origin size stride steps
    let mutable hits = 0
    for i in 0 .. out.Count - 1 do
        let p = out.[i]
        if p.Start <= x && x < p.Start + p.Length then hits <- hits + 1
    hits = (if origin <= x && x < origin + size then 1 else 0)

// The literal comparison in the assumption is only one possible path.
// Steps = 2 disproves the claim outside the preferred case.
[<ProveFails("returns false")>]
let otherFactor (steps: int) =
    Prove.Assume(steps = 1 || (steps > 1 && steps < 3))
    let out = ResizeArray<Interval>()
    emit out 0L 6L 3L steps
    out.Count = 2

[<ProveFails("returns false")>]
let wrongEndpoint (steps: int) =
    Prove.Assume((steps = 1))
    let out = ResizeArray<Interval>()
    emit out 0L 6L 3L steps
    out.[1].Start = 4L

[<ProveFails("indexes a list out of range")>]
let missingPiece (steps: int) =
    Prove.Assume((steps = 1))
    let out = ResizeArray<Interval>()
    emit out 0L 3L 3L steps
    out.[1].Length = 0L
