namespace LeetCode.SuccessfulPairs

open System

/// LeetCode 2300. Sort the potions once and find each qualifying suffix.
type Solution() =
    /// The first success and its predecessor delimit the qualifying suffix.
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member internal Count(potions: int[], spell: int, success: int64) =
        let mutable lo = 0
        let mutable hi = potions.Length
        while lo < hi do
#if PROOF
            Prove.Invariant(0 <= lo && lo <= hi && hi <= potions.Length)
            Prove.Invariant(lo = 0 || int64 potions[lo - 1] * int64 spell < success)
            Prove.Invariant(hi = potions.Length || int64 potions[hi] * int64 spell >= success)
            Prove.Decreases(int64 hi - int64 lo)
#endif
            let mid = lo + (hi - lo) / 2
            if int64 potions[mid] * int64 spell < success then lo <- mid + 1
            else hi <- mid
        potions.Length - lo

#if PROOF
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member internal CountAll(spells: int[], potions: int[], success: int64, j: int) =
#else
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member internal CountAll(spells: int[], potions: int[], success: int64) =
#endif
        let result = Array.zeroCreate<int> spells.Length
        let mutable i = 0
        while i < spells.Length do
#if PROOF
            Prove.Invariant(0 <= i && i <= spells.Length)
            Prove.Invariant(i <= j || (0 <= result[j] && result[j] <= potions.Length))
            Prove.Invariant(i <= j || result[j] = potions.Length ||
                int64 potions[potions.Length - result[j] - 1] * int64 spells[j] < success)
            Prove.Invariant(i <= j || result[j] = 0 ||
                int64 potions[potions.Length - result[j]] * int64 spells[j] >= success)
            Prove.Modifies(result, 0, result.Length)
            Prove.Decreases(int64 (spells.Length - i))
#endif
            result[i] <- Solution.Count(potions, spells[i], success)
            i <- i + 1
        result

    /// Sorting a copy preserves the original spell order even for aliased inputs.
    member _.SuccessfulPairs(spells: int[], potions: int[], success: int64) =
        let sorted = potions.Clone() :?> int[]
        Array.Sort<int>(sorted)
        Solution.CountAll(spells, sorted, success
#if PROOF
            , Prove.Observation<int>(0)
#endif
        )
