module LeetCode.Tribonacci.Proof

/// The three starting values and the recurrence uniquely determine every legal answer.
[<Prove; NoThrow; NoOverflow>]
let ThreeTerms (n: int) =
    Prove.Assume(0 <= n && n <= 37)
    let solution = Solution()
    let value = solution.Tribonacci(n)
    if n = 0 then value = 0
    elif n <= 2 then value = 1
    else
        int64 value = int64 (solution.Tribonacci(n - 1)) +
                      int64 (solution.Tribonacci(n - 2)) + int64 (solution.Tribonacci(n - 3))
