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
