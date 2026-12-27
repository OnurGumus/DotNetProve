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
