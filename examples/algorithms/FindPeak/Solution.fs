namespace LeetCode.FindPeak

/// LeetCode 162. Follow the uphill edge to retain a peak.
type Solution() =
    /// At convergence the single retained index beats both outside neighbors.
    member _.FindPeakElement(nums: int[]) =
        let mutable lo = 0
        let mutable hi = nums.Length - 1
        while lo < hi do
            let mid = lo + (hi - lo) / 2
            if nums[mid] < nums[mid + 1] then lo <- mid + 1 else hi <- mid
        lo
