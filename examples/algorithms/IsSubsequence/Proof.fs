module LeetCode.IsSubsequence.Proof

open System.Runtime.CompilerServices

/// Track all reachable prefix lengths. Descending updates prevent one letter
/// of the available text from matching two required positions.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let private canMatch (s: string) (t: string) =
    let possible = Array.zeroCreate<bool> (s.Length + 1)
    possible[0] <- true
    let mutable j = 0
    while j < t.Length do
        let mutable i = s.Length
        while i > 0 do
            if s[i-1] = t[j] && possible[i-1] then possible[i] <- true
            i <- i - 1
        j <- j + 1
    possible[s.Length]

/// The greedy scan succeeds exactly when the entire required string is reachable.
[<Prove; NoThrow; NoOverflow>]
let ExactlyWhenEmbedded (s: string) (t: string) =
    Prove.Assume(s.Length <= 100 && t.Length <= 10000)
    let expected = canMatch s t
    Solution().IsSubsequence(s, t) = expected
