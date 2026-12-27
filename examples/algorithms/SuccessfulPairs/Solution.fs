namespace LeetCode.SuccessfulPairs

open System

/// LeetCode 2300. Sort the potions once and find each qualifying suffix.
type Solution() =
    /// The first success and its predecessor delimit the qualifying suffix.
    static member internal Count(potions: int[], spell: int, success: int64) =
        let mutable lo = 0
        let mutable hi = potions.Length
        while lo < hi do
            let mid = lo + (hi - lo) / 2
            if int64 potions[mid] * int64 spell < success then lo <- mid + 1
            else hi <- mid
        potions.Length - lo

    static member internal CountAll(spells: int[], potions: int[], success: int64) =
        let result = Array.zeroCreate<int> spells.Length
        let mutable i = 0
        while i < spells.Length do
            result[i] <- Solution.Count(potions, spells[i], success)
            i <- i + 1
        result

    /// Sorting a copy preserves the original spell order even for aliased inputs.
    member _.SuccessfulPairs(spells: int[], potions: int[], success: int64) =
        let sorted = Array.sort potions
        Solution.CountAll(spells, sorted, success)
