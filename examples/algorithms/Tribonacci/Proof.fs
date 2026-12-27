module LeetCode.Tribonacci.Proof

/// The three starting values and the recurrence uniquely determine every legal answer.
[<Prove; NoThrow; NoOverflow>]
let ThreeTerms (n: int) =
    Prove.Assume(0 <= n && n <= 37)
    let terms = Array.zeroCreate<int64> 38
    terms[1] <- 1L
    terms[2] <- 1L
    for i = 3 to terms.Length - 1 do
        terms[i] <- terms[i - 3] + terms[i - 2] + terms[i - 1]
    int64 (Solution().Tribonacci(n)) = terms[n]
