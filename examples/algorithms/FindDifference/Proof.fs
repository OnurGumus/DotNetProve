module LeetCode.FindDifference.Proof

open System
open System.Collections.Generic
open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

/// Membership checks completeness. Strict order rules out repeated entries.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let private exactRow (row: IList<int>) (value: int) (belongs: bool) =
    (Contract.Exists(0, row.Count, fun i -> row[i] = value) = belongs) &&
    Contract.ForAll(0, row.Count, fun i ->
        -1000 <= row[i] && row[i] <= 1000 && (i = 0 || row[i-1] < row[i]))

/// Observe an arbitrary allowed value, even if both inputs are the same array.
[<Prove; NoThrow; NoOverflow>]
let BothDifferences (nums1: int[]) (nums2: int[]) (value: int) =
    Prove.Assume(Prove.LengthBetween(nums1, 1, 1000))
    Prove.Assume(Prove.LengthBetween(nums2, 1, 1000))
    Prove.Assume(-1000 <= value && value <= 1000)
    Prove.Assume(Prove.AllBetween(nums1, -1000, 1000))
    Prove.Assume(Prove.AllBetween(nums2, -1000, 1000))
    Prove.ReadOnly(nums1)
    Prove.ReadOnly(nums2)
    let a = nums1.AsSpan().Count(value) > 0
    let b = nums2.AsSpan().Count(value) > 0
    let result = Solution().FindDifference(nums1, nums2)
    result.Count = 2 && exactRow result[0] value (a && not b) && exactRow result[1] value (b && not a)
