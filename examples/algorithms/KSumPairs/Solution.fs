namespace LeetCode.KSumPairs

open System.Collections.Generic

/// Record unpaired values until their partners arrive.
type Solution() =
    /// Consuming a partner removes one copy, so no index can be used twice.
    member _.MaxOperations(nums: int[], k: int) =
        let waiting = Dictionary<int,int>()
        let mutable pairs = 0
        let mutable i = 0
        while i < nums.Length do
            let value = nums[i]
            let partner = k - value
            let mutable available = 0
            if waiting.TryGetValue(partner, &available) && available > 0 then
                waiting[partner] <- available - 1
                pairs <- pairs + 1
            else
                let mutable copies = 0
                waiting.TryGetValue(value, &copies) |> ignore
                waiting[value] <- copies + 1
            i <- i + 1
        pairs
