module AllocationChecks

[<NoAlloc>]
let isSmall (n: int) = n < 8

[<NoAlloc; ProveFails("allocates: new array")>]
let makesArray (n: int) =
    Prove.Assume(n > 0)
    (Array.zeroCreate<int> n).Length
