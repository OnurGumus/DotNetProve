module LeetCode.ReverseVowels.Proof

open System

/// Match vowel ranks from opposite ends. Every non-vowel keeps its position.
[<Prove; NoThrow; NoOverflow>]
let ReversesOnlyVowels (s: string) (i: int) (j: int) =
    Prove.Assume(1 <= s.Length && s.Length <= 300000)
    Prove.Assume(0 <= i && i < s.Length && 0 <= j && j < s.Length)
    let vowels = "AEIOUaeiou"
    let before = s.AsSpan(0, i).CountAny(vowels.AsSpan())
    let after = s.AsSpan(j+1).CountAny(vowels.AsSpan())
    let result = Solution().ReverseVowels(s)
    result.Length = s.Length &&
    (if not (vowels.Contains(s[i])) then result[i] = s[i]
     else not (vowels.Contains(s[j])) || before <> after || result[i] = s[j])
