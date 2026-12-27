module LeetCode.SuccessfulPairs.Proof

[<ProofProjection; System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let private FromPotions (spells: int[], sorted: int[], success: int64, j: int) =
    Solution().SuccessfulPairs(spells, Prove.BeforeSort(sorted, j), success)

/// The returned boundary has a failure just before it and a success at it whenever those positions exist.
[<Prove; NoThrow; NoOverflow>]
let SuffixBoundary (a: int[]) (spell: int) (success: int64) =
    Prove.Assume(1 <= a.Length && a.Length <= 100000)
    Prove.Assume(1 <= spell && spell <= 100000)
    Prove.Assume(1L <= success && success <= 10000000000L)
    let start = a.Length - Solution.Count(a, spell, success)
    0 <= start && start <= a.Length && (start = 0 || int64 a[start - 1] * int64 spell < success) &&
        (start = a.Length || int64 a[start] * int64 spell >= success)

[<Prove; NoThrow; NoOverflow>]
let EveryBoundary (spells: int[]) (potions: int[]) (success: int64) (j: int) =
    Prove.Modifies(spells, 0, 0)
    Prove.Modifies(potions, 0, 0)
    Prove.Assume(1 <= spells.Length && spells.Length <= 100000)
    Prove.Assume(1 <= potions.Length && potions.Length <= 100000)
    Prove.Assume(not (obj.ReferenceEquals(spells, potions)))
    Prove.Assume(1L <= success && success <= 10000000000L)
    Prove.Assume(0 <= j && j < spells.Length)
    let result = FromPotions(spells, potions, success, j)
    if result.Length <> spells.Length then false
    else
        let start = potions.Length - result[j]
        0 <= start && start <= potions.Length &&
            (start = 0 || int64 potions[start - 1] * int64 spells[j] < success) &&
            (start = potions.Length || int64 potions[start] * int64 spells[j] >= success)

[<Prove; NoThrow; NoOverflow>]
let IncreasingProducts (spell: int) (smaller: int) (larger: int) =
    Prove.Assume(1 <= spell && spell <= 100000)
    Prove.Assume(1 <= smaller && smaller <= larger && larger <= 100000)
    int64 smaller * int64 spell <= int64 larger * int64 spell
