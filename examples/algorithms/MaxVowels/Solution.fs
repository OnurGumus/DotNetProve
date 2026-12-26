namespace LeetCode.MaxVowels

/// Count repeated vowels once per position.
type Solution() =
    /// One vowel may arrive and another may leave on the same step.
    member _.MaxVowels(s: string, k: int) =
        let mutable count = 0
        let mutable best = 0
        let mutable i = 0
        while i < s.Length do
            if "aeiou".Contains(s[i]) then count <- count + 1
            if i >= k && "aeiou".Contains(s[i-k]) then count <- count - 1
            if i + 1 >= k && count >= best then best <- count
            i <- i + 1
        best
