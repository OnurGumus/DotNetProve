module LeetCode.HouseRobber.Proof

open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

/// A legal optimum must equal one of the two available payouts.
let private optimal earlier skip cash total =
    let take = int64 earlier + int64 cash
    total >= skip && int64 total >= take && (total = skip || int64 total = take)

/// Entry i + 1 covers i houses. Two leading zeroes also cover the first take.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let private totals (nums: int[]) =
    let t = Array.zeroCreate<int> (nums.Length + 2)
    let mutable i = 0
    while i < nums.Length do
        Prove.Invariant(t[0] = 0 && t[1] = 0)
        Prove.Invariant(0 <= t[i] && t[i] <= t[i+1] && t[i+1] <= 400 * i)
        Prove.Invariant(Contract.ForAll(0, i, fun j -> optimal t[j] t[j+1] nums[j] t[j+2]))
        let skip = t[i+1]
        let take = t[i] + nums[i]
        t[i+2] <- System.Math.Max(skip, take)
        i <- i + 1
    t

/// Compare with any legal selection. If the previous house was skipped,
/// the same selection fits into the shorter prefix as well.
[<Prove; NoThrow; NoOverflow>]
let UpperBound (nums: int[]) (chosen: bool[]) =
    Prove.Assume(1 <= nums.Length && nums.Length <= 100)
    Prove.Assume(Contract.ForAll(0, nums.Length, fun i -> 0 <= nums[i] && nums[i] <= 400))
    Prove.Assume(chosen.Length = nums.Length)
    Prove.Assume(Contract.ForAll(1, chosen.Length, fun i -> not chosen[i-1] || not chosen[i]))
    Prove.Modifies(nums, 0, 0)
    let t = totals nums
    let result = Solution().Rob(nums)
    Contract.Assert((result = t[nums.Length+1]))
    let mutable sum = 0
    let mutable i = 0
    while i < nums.Length do
        Prove.Invariant(0 <= sum && sum <= 400 * i)
        Prove.Invariant(sum <= t[i+1])
        Prove.Invariant((i > 0 && chosen[i-1]) || sum <= t[i])
        if chosen[i] then sum <- sum + nums[i]
        i <- i + 1
    sum <= result

/// Walk backward through the table. A strict increase forces a take,
/// which consumes two positions and leaves the rest of the payout available.
[<Prove; NoThrow; NoOverflow>]
let Attainable (nums: int[]) =
    Prove.Assume(1 <= nums.Length && nums.Length <= 100)
    Prove.Assume(Contract.ForAll(0, nums.Length, fun i -> 0 <= nums[i] && nums[i] <= 400))
    Prove.Modifies(nums, 0, 0)
    let t = totals nums
    let result = Solution().Rob(nums)
    Contract.Assert((result = t[nums.Length+1]))
    let mutable left = nums.Length
    let mutable collected = 0
    let mutable last = nums.Length + 1
    while left > 0 do
        Prove.Invariant(-1 <= left && left < last)
        Prove.Invariant(0 <= collected && collected <= 400 * (nums.Length - left))
        Prove.Invariant(int64 collected + int64 t[left+1] = int64 result)
        if t[left+1] = t[left] then left <- left - 1
        else
            let index = left - 1
            Contract.Assert(index + 1 < last)
            last <- index
            collected <- collected + nums[index]
            left <- left - 2
    collected = result
