module LeetCode.CountingBits.Proof

open System
open System.Diagnostics.Contracts

/// The zero entry and the quotient and remainder rule uniquely determine the population count of every entry.
[<Prove; NoThrow; NoOverflow>]
let EveryBitCount (n: int) =
    Prove.Assume(0 <= n && n <= 100000)
    let a = Solution().CountBits(n)
    a.Length = n + 1 && a[0] = 0 &&
        Contract.ForAll(1, a.Length, fun i -> a[i] = a[i / 2] + i % 2)

[<LoopProof("CountBits")>]
let CountBitsLoop (counts: int[]) (i: int) =
    Prove.Invariant(1 <= i && i <= counts.Length)
    Prove.Invariant(counts[0] = 0)
    Prove.Invariant(System.Diagnostics.Contracts.Contract.ForAll(1, i, fun j ->
        0 <= counts[j] && counts[j] <= j && int64 counts[j] = int64 counts[j / 2] + int64 (j % 2)))
    int64 (counts.Length - i)
