namespace LeetCode.UniqueOccurrences

/// Offset signed values so every possible input has its own slot.
type Solution() =
    static member private Profile(arr: int[], counts: int[]) =
        let mutable i = 0
        while i < arr.Length do
            let slot = arr[i] + 1000
            counts[slot] <- counts[slot] + 1
            i <- i + 1

    /// Record the first owner of each positive frequency. Adding one reserves zero for unseen.
    member _.UniqueOccurrences(arr: int[]) =
        let counts = Array.zeroCreate<int> 2001
        Solution.Profile(arr, counts)
        let owner = Array.zeroCreate<int> (arr.Length + 1)
        let mutable unique = true
        let mutable i = 0
        while unique && i < counts.Length do
            let frequency = counts[i]
            if frequency <> 0 then
                if owner[frequency] <> 0 then unique <- false
                else owner[frequency] <- i + 1
            i <- i + 1
        unique
