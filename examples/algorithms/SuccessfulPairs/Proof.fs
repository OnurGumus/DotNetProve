module LeetCode.SuccessfulPairs.Proof

/// The returned boundary has a failure just before it and a success at it whenever those positions exist.
[<Prove; NoThrow; NoOverflow>]
let SuffixBoundary (a: int[]) (spell: int) (success: int64) =
    Prove.Assume(1 <= a.Length && a.Length <= 100000)
    Prove.Assume(1 <= spell && spell <= 100000)
    Prove.Assume(1L <= success && success <= 10000000000L)
    let start = a.Length - Solution.Count(a, spell, success)
    0 <= start && start <= a.Length && (start = 0 || int64 a[start - 1] * int64 spell < success) &&
        (start = a.Length || int64 a[start] * int64 spell >= success)

// Each original occurrence has its own position, even when values tie.
[<Prove; NoThrow; NoOverflow>]
let EveryPair (spells: int[]) (potions: int[]) (success: int64) (j: int) (k: int) =
    Prove.Assume(1 <= spells.Length && spells.Length <= 100000)
    Prove.Assume(1 <= potions.Length && potions.Length <= 100000)
    Prove.Assume(1L <= success && success <= 10000000000L)
    Prove.Assume(0 <= j && j < spells.Length)
    Prove.Assume(0 <= k && k < potions.Length)
    Prove.Assume(1 <= spells[j] && spells[j] <= 100000)
    let position = Prove.SortedIndex(potions, k)
    let qualifies = int64 potions[k] * int64 spells[j] >= success
    let result = Solution().SuccessfulPairs(spells, potions, success)
    if result.Length <> spells.Length then false
    else
        let count = result[j]
        0 <= count && count <= potions.Length &&
            ((position >= potions.Length - count) = qualifies)

// A small witness for an incorrect tie test or an in-place sort of the shared input.
[<Prove>]
let SharedInputs () =
    let shared = [|2; 1|]
    let result = Solution().SuccessfulPairs(shared, shared, 2L)
    result[0] = 2 && result[1] = 1

[<Prove; NoThrow; NoOverflow>]
let IncreasingProducts (spell: int) (smaller: int) (larger: int) =
    Prove.Assume(1 <= spell && spell <= 100000)
    Prove.Assume(1 <= smaller && smaller <= larger && larger <= 100000)
    int64 smaller * int64 spell <= int64 larger * int64 spell
