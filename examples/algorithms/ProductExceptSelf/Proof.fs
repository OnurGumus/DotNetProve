module LeetCode.ProductExceptSelf.Proof

open System
open System.Runtime.CompilerServices

/// Multiply only the entries strictly before stop.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let private before (nums: int[]) stop =
    let mutable product = 1
    let mutable i = 0
    while i < stop do
        product <- product * nums[i]
        i <- i + 1
    product

/// Starting at the far end gives the empty suffix the value one.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let private fromIndex (nums: int[]) start =
    let mutable product = 1
    let mutable i = nums.Length
    while i > start do
        i <- i - 1
        product <- product * nums[i]
    product

/// Leaving a gap of one between the scans omits exactly the chosen factor.
[<Prove; NoThrow>]
let EveryProduct (nums: int[]) (k: int) =
    Prove.Assume(2 <= nums.Length && nums.Length <= 100000)
    Prove.Assume(0 <= k && k < nums.Length)
    Prove.Modifies(nums, 0, 0)
    let left = before nums k
    let right = fromIndex nums (k + 1)
    let answer = Solution().ProductExceptSelf(nums)
    answer.Length = nums.Length && answer[k] = left * right

/// A wrapped product agrees with its mathematical value whenever the latter fits.
[<Prove; NoThrow; NoOverflow>]
let ExactWhenRepresentable (x: int) (y: int) =
    let exact = Math.BigMul(x, y)
    Prove.Assume(int64 Int32.MinValue <= exact && exact <= int64 Int32.MaxValue)
    int64 (x * y) = exact
