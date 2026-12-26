namespace LeetCode.ReverseVowels

open System

/// Skip consonants independently at the two ends of the remaining interval.
type Solution() =
    /// Read both vowels from the immutable input so a swap cannot erase its second source.
    member _.ReverseVowels(s: string) =
        let letters = s.ToCharArray()
        let mutable left = 0
        let mutable right = s.Length - 1
        while left < right do
            if not ("aeiouAEIOU".Contains(s[left])) then left <- left + 1
            elif not ("aeiouAEIOU".Contains(s[right])) then right <- right - 1
            else
                letters[left] <- s[right]
                letters[right] <- s[left]
                left <- left + 1
                right <- right - 1
        String(letters)
