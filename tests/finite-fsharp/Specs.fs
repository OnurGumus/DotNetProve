module Specs

[<Prove; NoThrow>]
let NegativeLength () =
    let n = Prove.EachInt(-1, 1)
    let values = Array.zeroCreate<int> n
    values.Length = n

[<Prove; NoThrow; NoOverflow>]
let UnsignedSum () =
    let i = Prove.EachInt(0, 1)
    let data = ResizeArray<uint32>()
    data.Add(System.UInt32.MaxValue)
    data.Add(1u)
    data[i] + data[1 - i] = 0u

[<Prove>]
let InclusiveBounds () =
    Prove.LengthBetween([| -2; 3 |], 2, 2) && Prove.AllBetween([| -2; 3 |], -2, 3) &&
    not (Prove.LengthBetween([||], 1, 2)) && not (Prove.AllBetween([| -3 |], -2, 3)) &&
    Prove.AllBetween([||], 0, 0)

[<Prove>]
let ReadsInput (values: int[]) =
    Prove.Assume(not (isNull values) && values.Length = 1)
    Prove.ReadOnly(values)
    values.Length = 1

[<Prove>]
let WritesInput (values: int[]) =
    Prove.Assume(not (isNull values) && values.Length = 1)
    Prove.ReadOnly(values)
    values[0] <- 1

[<Prove>]
let WritesInLoop (values: int[]) =
    Prove.Assume(not (isNull values) && values.Length > 0)
    let mutable i = 0
    while i < values.Length do
        Prove.Invariant(i >= 0)
        Prove.ReadOnly(values)
        values[i] <- 0
        i <- i + 1
