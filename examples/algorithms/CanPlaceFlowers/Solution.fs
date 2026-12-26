namespace LeetCode.CanPlaceFlowers

type Solution() =
    /// Plant at the earliest legal spot. A later choice would leave less room on the right.
    member _.CanPlaceFlowers(bed: int[], n: int) =
        let mutable count = 0
        let mutable plantedLeft = false
        let mutable i = 0
        while i < bed.Length do
            plantedLeft <-
                not plantedLeft && bed[i] = 0 && (i = 0 || bed[i-1] = 0) &&
                (i + 1 = bed.Length || bed[i+1] = 0)
            if plantedLeft then count <- count + 1
            i <- i + 1
        count >= n
