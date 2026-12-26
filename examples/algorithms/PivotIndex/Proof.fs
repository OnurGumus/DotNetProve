module LeetCode.PivotIndex.Proof

open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

/// Entry i includes exactly the elements before index i.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let private prefixSums (nums: int[]) =
    let sums = Array.zeroCreate<int> (nums.Length + 1)
    let mutable i = 0
    while i < nums.Length do
        sums[i+1] <- sums[i] + nums[i]
        i <- i + 1
    sums

let private balanced (sums: int[]) i =
    int64 sums[i] = int64 sums[sums.Length-1] - int64 sums[i+1]

/// A returned pivot balances both sides. Every earlier index fails the same test.
[<Prove; NoThrow; NoOverflow>]
let FirstPivot (nums: int[]) =
    Prove.Assume(1 <= nums.Length && nums.Length <= 10000)
    Prove.Assume(Contract.ForAll(0, nums.Length, fun j -> -1000 <= nums[j] && nums[j] <= 1000))
    Prove.Modifies(nums, 0, 0)
    let sums = prefixSums nums
    let result = Solution().PivotIndex(nums)
    (result = -1 || 0 <= result && result < nums.Length && balanced sums result) &&
    Contract.ForAll(0, (if result = -1 then nums.Length else result), fun i -> not (balanced sums i))
