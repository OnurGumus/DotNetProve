module LeetCode.Tilings.Proof

open System
open System.Diagnostics.Contracts

/// Compare the rolling registers with the unique modular sequence, including widths one and two.
[<Prove; NoThrow; NoOverflow>]
let BoardRecurrence (n: int) (ways: int[]) =
    Prove.Assume(1 <= n && n <= 1000)
    Prove.Assume(ways.Length = n + 3 && ways[0] = 1 && ways[1] = 1 && ways[2] = 2)
    Prove.Assume(Contract.ForAll(0, ways.Length, fun i -> 0 <= ways[i] && ways[i] < 1000000007))
    Prove.Assume(Contract.ForAll(3, ways.Length, fun i -> int64 ways[i] = (int64 ways[i - 3] + 2L * int64 ways[i - 1]) % 1000000007L))
    Solution().NumTilings(n) = ways[n]

// Two bits per column. Cover the first vacant cell to avoid counting
// different orders of placing the same tiles.
let private place mask target tile =
    let first = if (mask &&& 1) = 0 then 1 else 2
    if (mask &&& tile) <> 0 || (tile &&& first) = 0 then 0
    else
        let filled = mask ||| tile
        if (filled &&& 3) = 3 then
            if (filled >>> 2) = target then 1 else 0
        elif (filled &&& 10) <> 0 then 0
        elif ((filled ||| 10) >>> 2) = target then 1
        else 0

let private choices mask target =
    if mask = 3 then
        if target = 0 then 1 else 0
    else
        // Vertical, two horizontal positions and four rotations of an L.
        place mask target 3 + place mask target 5 + place mask target 10 +
        place mask target 7 + place mask target 11 + place mask target 13 + place mask target 14

let private next target clear top bottom both =
    int64 (choices 0 target) * clear + int64 (choices 1 target) * top +
    int64 (choices 2 target) * bottom + int64 (choices 3 target) * both

let private fromMask mask =
    let a = int64 (choices mask 0)
    let b = int64 (choices mask 1)
    let c = int64 (choices mask 2)
    let d = int64 (choices mask 3)
    let second = next 0 a b c d
    let top = next 1 a b c d
    let bottom = next 2 a b c d
    let filled = next 3 a b c d
    let third = next 0 second top bottom filled
    third = 2L * second + (if mask = 0 then 1L else 0L) &&
    (mask <> 0 || a = 1L && second = 2L)

/// Each incoming tiling has exactly one of the four frontier masks.
[<Prove; NoThrow; NoOverflow>]
let TilingFrontier () =
    fromMask 0 && fromMask 1 && fromMask 2 && fromMask 3

[<LoopProof("NumTilings")>]
let NumTilingsLoop (n: int) (a: int) (b: int) (c: int) (i: int) (ways: int[]) =
    Prove.Invariant(3 <= i && i <= n + 1)
    Prove.Invariant(a = ways[i - 3] && b = ways[i - 2] && c = ways[i - 1])
    int64 (n + 1 - i)
