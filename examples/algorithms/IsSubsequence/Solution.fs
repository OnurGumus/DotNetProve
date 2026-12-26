namespace LeetCode.IsSubsequence

/// Match each required character at its earliest available occurrence.
type Solution() =
    /// Earlier matches leave at least as much room for the remaining suffix.
    member _.IsSubsequence(s: string, t: string) =
        let mutable matched = 0
        let mutable j = 0
        while j < t.Length do
            if matched < s.Length && s[matched] = t[j] then matched <- matched + 1
            j <- j + 1
        matched = s.Length
