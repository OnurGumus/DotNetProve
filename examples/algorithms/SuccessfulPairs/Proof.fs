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

[<Prove; NoThrow; NoOverflow>]
let EveryBoundary (spells: int[]) (potions: int[]) (success: int64) (j: int) =
    Prove.Assume(1 <= spells.Length && spells.Length <= 100000)
    Prove.Assume(1 <= potions.Length && potions.Length <= 100000)
    Prove.Assume(not (obj.ReferenceEquals(spells, potions)))
    Prove.Assume(1L <= success && success <= 10000000000L)
    Prove.Assume(0 <= j && j < spells.Length)
    let result = Solution.CountAll(spells, potions, success)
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

[<LoopProof("Count")>]
let CountLoop (potions: int[]) (spell: int) (success: int64) (lo: int) (hi: int) =
    Prove.Invariant(0 <= lo && lo <= hi && hi <= potions.Length)
    Prove.Invariant(lo = 0 || int64 potions[lo - 1] * int64 spell < success)
    Prove.Invariant(hi = potions.Length || int64 potions[hi] * int64 spell >= success)
    int64 hi - int64 lo

[<LoopProof("CountAll")>]
let CountAllLoop (spells: int[]) (potions: int[]) (success: int64) (i: int) (result: int[]) (j: int) =
    Prove.Invariant(0 <= i && i <= spells.Length)
    Prove.Invariant(i <= j || (0 <= result[j] && result[j] <= potions.Length))
    Prove.Invariant(i <= j || result[j] = potions.Length ||
        int64 potions[potions.Length - result[j] - 1] * int64 spells[j] < success)
    Prove.Invariant(i <= j || result[j] = 0 ||
        int64 potions[potions.Length - result[j]] * int64 spells[j] >= success)
    int64 (spells.Length - i)
