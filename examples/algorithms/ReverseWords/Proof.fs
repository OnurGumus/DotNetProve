module LeetCode.ReverseWords.Proof

open System.Runtime.CompilerServices

/// Count letters plus one separator at the start of each word in the suffix.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let private size (s: string) start =
    let mutable total = 0
    let mutable i = start
    while i < s.Length do
        if s[i] <> ' ' then
            total <- total + 1
            if i = 0 || s[i-1] = ' ' then total <- total + 1
        i <- i + 1
    total

/// A character keeps its position inside the word and follows all words originally to its right.
[<Prove; NoThrow; NoOverflow>]
let WordPositions (s: string) (position: int) =
    Prove.Assume(1 <= s.Length && s.Length <= 10000)
    Prove.Assume(0 <= position && position < s.Length && s[position] <> ' ')
    let start = s.LastIndexOf(' ', position) + 1
    let next = s.IndexOf(' ', position)
    let stop = if next < 0 then s.Length else next
    let result = Solution().ReverseWords(s)
    let offset = size s stop
    result.Length = size s 0 - 1 && result[offset + (position - start)] = s[position] &&
    (offset = 0 || result[offset-1] = ' ')
