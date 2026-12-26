module LeetCode.KSumPairs.Proof

open System
open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

/// The smaller count limits disjoint pairs. A value that pairs with
/// itself contributes one pair for every two copies.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let private gain (nums: int[]) k i =
    let value = nums[i]
    let partner = k - value
    let prefix = nums.AsSpan(0, i)
    let copies = prefix.Count(value)
    if value = partner then (copies + 1) / 2 - copies / 2
    else
        let others = prefix.Count(partner)
        Math.Min(copies + 1, others) - Math.Min(copies, others)

/// Accumulate the change in the optimum as each new element arrives.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let private optima (nums: int[]) k =
    let best = Array.zeroCreate<int> (nums.Length + 1)
    let mutable i = 0
    while i < nums.Length do
        Prove.Invariant(best[0] = 0 && 0 <= best[i] && best[i] <= i)
        Prove.Invariant(Contract.ForAll(0, i, fun j ->
            int64 best[j+1] = int64 best[j] + int64 (gain nums k j)))
        best[i+1] <- best[i] + gain nums k i
        i <- i + 1
    best

/// Check the dictionary against counts obtained directly from the input.
[<Prove; NoThrow; NoOverflow>]
let MaximumPairs (nums: int[]) (k: int) =
    Prove.Assume(1 <= nums.Length && nums.Length <= 100000 && 1 <= k && k <= 1000000000)
    Prove.Assume(Contract.ForAll(0, nums.Length, fun i -> 1 <= nums[i] && nums[i] <= 1000000000))
    Prove.Modifies(nums, 0, 0)
    let best = optima nums k
    Solution().MaxOperations(nums, k) = best[nums.Length]
