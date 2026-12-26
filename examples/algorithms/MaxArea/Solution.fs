namespace LeetCode.MaxArea

open System

/// A shorter wall cannot improve when its partner moves closer.
type Solution() =
    /// Evaluate the widest remaining pair before discarding its limiting wall.
    member _.MaxArea(height: int[]) =
        let mutable left = 0
        let mutable right = height.Length - 1
        let mutable best = 0
        while left < right do
            let area = (right-left) * Math.Min(height[left], height[right])
            if area > best then best <- area
            if height[left] <= height[right] then left <- left + 1
            else right <- right - 1
        best
