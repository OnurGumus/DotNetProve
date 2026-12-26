module LeetCode.GcdOfStrings.Proof

open System.Diagnostics.Contracts

/// A nonempty answer tiles both strings without leaving a partial copy.
[<Prove; NoThrow; NoOverflow>]
let DividesBoth (a: string) (b: string) =
    Prove.Assume(1 <= a.Length && a.Length <= 1000)
    Prove.Assume(1 <= b.Length && b.Length <= 1000)
    let result = Solution().GcdOfStrings(a, b)
    let n = result.Length
    n = 0 || (n <= a.Length && n <= b.Length &&
        a.Length % n = 0 && b.Length % n = 0 &&
        Contract.ForAll(0, n, fun i -> a[i] = result[i] && b[i] = result[i]) &&
        Contract.ForAll(n, a.Length, fun i -> a[i] = a[i-n]) &&
        Contract.ForAll(n, b.Length, fun i -> b[i] = b[i-n]))

/// Any positive common period d is a lower bound on the answer's length.
[<Prove; NoThrow; NoOverflow>]
let Longest (a: string) (b: string) (d: int) =
    Prove.Assume(1 <= a.Length && a.Length <= 1000)
    Prove.Assume(1 <= b.Length && b.Length <= 1000)
    Prove.Assume(1 <= d && d <= a.Length && d <= b.Length)
    Prove.Assume(a.Length % d = 0 && b.Length % d = 0)
    Prove.Assume(Contract.ForAll(0, d, fun i -> a[i] = b[i]))
    Prove.Assume(Contract.ForAll(d, a.Length, fun i -> a[i] = a[i-d]))
    Prove.Assume(Contract.ForAll(d, b.Length, fun i -> b[i] = b[i-d]))
    Solution().GcdOfStrings(a, b).Length >= d
