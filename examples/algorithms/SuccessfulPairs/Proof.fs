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
