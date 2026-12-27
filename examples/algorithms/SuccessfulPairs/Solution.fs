namespace LeetCode.SuccessfulPairs

open System

/// LeetCode 2300. Sort the potions once and find each qualifying suffix.
type Solution() =
    /// The first success and its predecessor delimit the qualifying suffix.
    static member internal Count(potions: int[], spell: int, success: int64) =
        let mutable lo = 0
        let mutable hi = potions.Length
        while lo < hi do
#if PROOF
            Prove.Invariant(0 <= lo && lo <= hi && hi <= potions.Length)
            Prove.Invariant(lo = 0 || int64 potions[lo - 1] * int64 spell < success)
            Prove.Invariant(hi = potions.Length || int64 potions[hi] * int64 spell >= success)
            Prove.Decreases(int64 (hi - lo))
#endif
            let mid = lo + (hi - lo) / 2
            if int64 potions[mid] * int64 spell < success then lo <- mid + 1
            else hi <- mid
        potions.Length - lo

    /// Sorting once lets all spells reuse the same order.
    member _.SuccessfulPairs(spells: int[], potions: int[], success: int64) =
        Array.sortInPlace potions
        spells |> Array.map (fun s -> Solution.Count(potions, s, success))
