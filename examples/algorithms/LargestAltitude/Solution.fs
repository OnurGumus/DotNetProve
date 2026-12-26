namespace LeetCode.LargestAltitude

/// Keep the best altitude reached so far, including the starting point.
type Solution() =
    /// A downhill-only trip has maximum altitude zero.
    member _.LargestAltitude(gain: int[]) =
        let mutable altitude = 0
        let mutable highest = 0
        let mutable i = 0
        while i < gain.Length do
            altitude <- altitude + gain[i]
            highest <- System.Math.Max(altitude, highest)
            i <- i + 1
        highest
