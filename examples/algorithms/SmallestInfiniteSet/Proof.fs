module LeetCode.SmallestInfiniteSet.Proof

/// Every represented number is present before the first call.
[<Prove; NoThrow; NoOverflow>]
let InitiallyPresent (i: int) =
    Prove.Assume(0 <= i && i <= 1000)
    let set = SmallestInfiniteSet()
    set.Missing.Length = 1001 && not set.Missing[i]

/// Any free slot bounds the search. The returned number alone becomes absent.
[<Prove; NoThrow; NoOverflow>]
let FirstPresent (set: SmallestInfiniteSet) (free: int) (i: int) =
    let slots = set.Missing
    Prove.Assume(slots.Length = 1001)
    Prove.Assume(0 <= free && free < slots.Length && not slots[free])
    Prove.Assume(0 <= i && i < slots.Length)
    let absent = slots[i]
    let first = set.PopSmallest() - 1
    0 <= first && first <= free &&
        (i >= first || absent) && (i <> first || not absent) &&
        set.Missing[i] = (i = first || absent)

/// Restoration is idempotent because it always clears the corresponding bit.
[<Prove; NoThrow; NoOverflow>]
let RestoreOne (set: SmallestInfiniteSet) (num: int) (i: int) =
    Prove.Assume(set.Missing.Length = 1001 && 1 <= num && num <= 1000)
    Prove.Assume(0 <= i && i <= 1000)
    let absent = set.Missing[i]
    set.AddBack(num)
    if i + 1 = num then not set.Missing[i] else set.Missing[i] = absent

[<LoopProof("First")>]
let FirstLoop (removed: bool[]) (i: int) =
    Prove.Invariant(0 <= i && i <= removed.Length)
    Prove.Invariant(System.Diagnostics.Contracts.Contract.ForAll(0, i, fun j -> removed[j]))
    int64 (removed.Length - i)
