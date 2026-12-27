namespace LeetCode.UniquePaths


/// LeetCode 62. Split paths by their last move.
type Solution() =
    /// The first row has only one route per cell. Each sweep adds a down move.
    member _.UniquePaths(m: int, n: int) =
        let paths = Array.zeroCreate<int> n
        let mutable k = 0
        while k < n do
            paths[k] <- 1
            k <- k + 1
        let mutable i = 1
        while i < m do
            let mutable j = 1
            while j < n do
                paths[j] <- paths[j] + paths[j - 1]
                j <- j + 1
            i <- i + 1
        paths[n - 1]
