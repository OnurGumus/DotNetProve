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
    Solution().NumTilings(n, ways) = ways[n]
