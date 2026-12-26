module LeetCode.CanPlaceFlowers.Proof

open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

/// Check the original neighbors. Newly selected positions must also be nonadjacent.
let private free (bed: int[]) i =
    bed[i] = 0 && (i = 0 || bed[i-1] = 0) && (i + 1 = bed.Length || bed[i+1] = 0)

let private valid (bed: int[]) =
    1 <= bed.Length && bed.Length <= 20000 &&
    Contract.ForAll(0, bed.Length, fun i -> bed[i] = 0 || bed[i] = 1) &&
    Contract.ForAll(1, bed.Length, fun i -> bed[i] = 0 || bed[i-1] = 0)

/// Extending the prefix gives at most one more flower. A take excludes the previous position.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let private capacities (bed: int[]) =
    let best = Array.zeroCreate<int> (bed.Length+2)
    let mutable i = 0
    while i < bed.Length do
        Prove.Invariant(best[0] = 0 && best[1] = 0)
        Prove.Invariant(0 <= best[i] && best[i] <= best[i+1] && best[i+1] <= i)
        Prove.Invariant(best[i+1] <= best[i]+1)
        Prove.Invariant(Contract.ForAll(0, i, fun j ->
            best[j] <= best[j+1] && int64 best[j+1] <= int64 best[j]+1L &&
            int64 best[j+2] = (if free bed j then int64 best[j]+1L else int64 best[j+1])))
        let skip = best[i+1]
        let next = if free bed i then System.Math.Max(skip, best[i]+1) else skip
        best[i+2] <- next
        i <- i + 1
    best

/// Each strict increase gives a legal placement that attains the capacity.
[<Prove; NoThrow; NoOverflow>]
let FitsExactly (bed: int[]) (n: int) =
    Prove.Assume(valid bed)
    Prove.Assume(0 <= n && n <= bed.Length)
    Prove.Modifies(bed, 0, 0)
    let best = capacities bed
    let answer = Solution().CanPlaceFlowers(bed, n)
    answer = (best[bed.Length+1] >= n) && best[1] = 0 &&
    Contract.ForAll(0, bed.Length, fun i ->
        best[i+2] = best[i+1] ||
        (int64 best[i+2] = int64 best[i+1]+1L && free bed i && best[i] = best[i+1]))

/// Compare the capacity against every alternative legal planting.
[<Prove; NoThrow; NoOverflow>]
let Unbeatable (bed: int[]) (chosen: bool[]) =
    Prove.Assume(valid bed)
    Prove.Assume(chosen.Length = bed.Length)
    Prove.Assume(Contract.ForAll(0, bed.Length, fun i -> not chosen[i] || free bed i))
    Prove.Assume(Contract.ForAll(1, chosen.Length, fun i -> not chosen[i] || not chosen[i-1]))
    Prove.Modifies(bed, 0, 0)
    Prove.Modifies(chosen, 0, 0)
    let best = capacities bed
    let mutable other = 0
    let mutable i = 0
    while i < bed.Length do
        Prove.Invariant(0 <= other && other <= i && other <= best[i+1])
        Prove.Invariant(other <= best[i] || (i > 0 && chosen[i-1]))
        if chosen[i] then other <- other + 1
        i <- i + 1
    other <= best[bed.Length+1]
