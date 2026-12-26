module LeetCode.Tribonacci.Proof

open System
open System.Diagnostics.Contracts

/// The three starting values and the recurrence uniquely determine every legal answer.
[<Prove; NoThrow; NoOverflow>]
let ThreeTerms (n: int) (terms: int[]) =
    Prove.Assume(0 <= n && n <= 37)
    Prove.Assume(terms.Length = 38 && terms[0] = 0 && terms[1] = 1 && terms[2] = 1)
    Prove.Assume(Contract.ForAll(0, 38, fun i -> terms[i] >= 0))
    Prove.Assume(Contract.ForAll(3, 38, fun i -> int64 terms[i] = int64 terms[i - 3] + int64 terms[i - 2] + int64 terms[i - 1]))
    Solution().Tribonacci(n, terms) = terms[n]
