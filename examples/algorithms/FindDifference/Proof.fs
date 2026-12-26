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
    Prove.Assume(1 <= nums1.Length && nums1.Length <= 1000)
    Prove.Assume(1 <= nums2.Length && nums2.Length <= 1000)
    Prove.Assume(-1000 <= value && value <= 1000)
    Prove.Assume(Contract.ForAll(0, nums1.Length, fun j -> -1000 <= nums1[j] && nums1[j] <= 1000))
    Prove.Assume(Contract.ForAll(0, nums2.Length, fun j -> -1000 <= nums2[j] && nums2[j] <= 1000))
    Prove.Modifies(nums1, 0, 0)
    Prove.Modifies(nums2, 0, 0)
    let a = nums1.AsSpan().Count(value) > 0
    let b = nums2.AsSpan().Count(value) > 0
    let result = Solution().FindDifference(nums1, nums2)
    result.Count = 2 && exactRow result[0] value (a && not b) && exactRow result[1] value (b && not a)
