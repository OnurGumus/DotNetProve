module LeetCode.MaxVowels.Proof

/// An exact maximum must be attained by a substring of length k.
[<Prove; NoThrow; NoOverflow>]
let MostVowels (s: string) (k: int) =
    Prove.Assume(1 <= k && k <= s.Length && s.Length <= 100000)
    let best = Prove.Max(Prove.Count(Prove.Windows(s, k), "aeiou"))
    Solution().MaxVowels(s, k) = best
