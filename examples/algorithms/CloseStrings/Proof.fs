module LeetCode.CloseStrings.Proof

open System
open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

/// Count each letter directly from the original text.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let private letterCounts (input: string) =
    let counts = Array.zeroCreate<int> 26
    let mutable i = 0
    while i < counts.Length do
        counts[i] <- input.AsSpan().Count(char (i + int 'a'))
        i <- i + 1
    counts

/// Check both directions of the characterization, including absent letters.
[<Prove; NoThrow; NoOverflow>]
let SameLettersAndFrequencies (word1: string) (word2: string) =
    Prove.Assume(1 <= word1.Length && word1.Length <= 100000)
    Prove.Assume(1 <= word2.Length && word2.Length <= 100000)
    Prove.Assume(Contract.ForAll(0, word1.Length, fun i -> 'a' <= word1[i] && word1[i] <= 'z'))
    Prove.Assume(Contract.ForAll(0, word2.Length, fun i -> 'a' <= word2[i] && word2[i] <= 'z'))
    let a = letterCounts word1
    let b = letterCounts word2
    let sameLetters = Contract.ForAll(0, 26, fun i -> (a[i] = 0) = (b[i] = 0))
    let sameGroups =
        Contract.ForAll(0, word1.Length + 1, fun f -> a.AsSpan().Count(f) = b.AsSpan().Count(f))
    let result = Solution().CloseStrings(word1, word2)
    result = (word1.Length = word2.Length && sameLetters && sameGroups)
