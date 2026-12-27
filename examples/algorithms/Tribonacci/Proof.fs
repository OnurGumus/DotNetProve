module LeetCode.Tribonacci.Proof

open System
open System.Diagnostics.Contracts

/// The three starting values and the recurrence uniquely determine every legal answer.
[<Prove; NoThrow; NoOverflow>]
let ThreeTerms (n: int) (terms: int[]) =
    Prove.Assume(0 <= n && n <= 37)
    Prove.Assume(3 <= terms.Length && n < terms.Length && terms.Length <= 38 && terms[0] = 0 && terms[1] = 1 && terms[2] = 1)
    Prove.Assume(Contract.ForAll(0, terms.Length, fun i -> terms[i] >= 0))
    Prove.Assume(Contract.ForAll(3, terms.Length, fun i -> int64 terms[i] = int64 terms[i - 3] + int64 terms[i - 2] + int64 terms[i - 1]))
    Solution().Tribonacci(n) = terms[n]

[<LoopProof("Tribonacci")>]
let TribonacciLoop (n: int) (a: int) (b: int) (c: int) (i: int) (terms: int[]) =
    Prove.Invariant(3 <= i && i <= n + 1)
    Prove.Invariant(a = terms[i - 3] && b = terms[i - 2] && c = terms[i - 1])
    int64 (n + 1 - i)
