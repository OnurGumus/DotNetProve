module LeetCode.DecodeString.Proof

open System

/// Recover both the prefix and the final digit from the new repeat count.
[<Prove; NoThrow; NoOverflow>]
let DecimalPlace (prefix: int) (digit: char) =
    Prove.Assume(0 <= prefix && prefix <= 30)
    Prove.Assume('0' <= digit && digit <= '9')
    let n = Solution.AppendDigit(prefix, digit)
    n / 10 = prefix && n % 10 = int digit - int '0'
