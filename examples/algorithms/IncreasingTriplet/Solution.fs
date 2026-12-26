namespace LeetCode.IncreasingTriplet

/// Keep the smallest final values seen for subsequences of lengths one and two.
type Solution() =
    /// A third value must strictly exceed both thresholds. Ties only replace an endpoint.
    member _.IncreasingTriplet(nums: int[]) =
        let mutable smallest = System.Int32.MaxValue
        let mutable middle = System.Int32.MaxValue
        let mutable found = false
        let mutable i = 0
        while not found && i < nums.Length do
            let x = nums[i]
            if x <= smallest then smallest <- x
            elif x <= middle then middle <- x
            else found <- true
            i <- i + 1
        found
