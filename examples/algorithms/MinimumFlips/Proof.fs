module LeetCode.MinimumFlips.Proof

open System.Diagnostics.Contracts

/// A concrete repair attains the reported cost and no other legal pair of replacement bits is cheaper.
[<Prove; NoThrow; NoOverflow>]
let CheapestRepair (a: int) (b: int) (c: int) (x: int) (y: int) =
    Prove.Assume(0 <= a && a <= 1 && 0 <= b && b <= 1 && 0 <= c && c <= 1)
    Prove.Assume(0 <= x && x <= 1 && 0 <= y && y <= 1)
    let cost = Solution.Repair(a, b, c)
    let keepA = a &&& c
    let adjustB = if keepA = 0 then c else b &&& c
    (keepA ||| adjustB) = c && cost = (a ^^^ keepA) + (b ^^^ adjustB) &&
        ((x ||| y) <> c || cost <= (a ^^^ x) + (b ^^^ y))

/// A mismatching column costs one flip, with a second flip when both ones must clear.
[<Prove; NoThrow; NoOverflow>]
let AllColumns (a: int) (b: int) (c: int) (costs: int[]) =
    Prove.Assume(1 <= a && a <= 1000000000 && 1 <= b && b <= 1000000000 && 1 <= c && c <= 1000000000)
    let mismatch = (a ||| b) ^^^ c
    let twice = a &&& b &&& (~~~c)
    Prove.Assume(costs.Length = 31 && costs[0] = 0)
    Prove.Assume(Contract.ForAll(0, 31, fun i -> 0 <= costs[i] && costs[i] <= 2 * i))
    Prove.Assume(Contract.ForAll(0, 30, fun i ->
        int64 costs[i + 1] = int64 costs[i] + int64 ((mismatch >>> i) &&& 1) + int64 ((twice >>> i) &&& 1)))
    Solution().MinFlips(a, b, c) = costs[30]

[<LoopProof("MinFlips")>]
let MinFlipsLoop (flips: int) (i: int) (costs: int[]) =
    Prove.Invariant(0 <= i && i <= 30 && flips = costs[i])
    int64 (30 - i)
