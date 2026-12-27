namespace LeetCode.AsteroidCollision

open System
open System.Collections.Generic

/// LeetCode 735. Only a right mover followed by a left mover can collide.
type Solution() =
    /// Only an adjacent pair moving toward each other needs another reduction.
    static member internal Collides(top: int, rock: int) =
        top > 0 && rock < 0

    /// Opposite signs let one addition compare both magnitudes without taking abs.
    static member internal Duel(older: int, incoming: int) = older + incoming

    /// Keep challenging the top until the newcomer dies or can safely join the stack.
    member _.AsteroidCollision(asteroids: int[]) =
        let stack = ResizeArray<int>()
        for rock in asteroids do
            let mutable alive = true
            while alive && stack.Count > 0 && Solution.Collides(stack[stack.Count - 1], rock) do
                let result = Solution.Duel(stack[stack.Count - 1], rock)
                if result <= 0 then stack.RemoveAt(stack.Count - 1)
                alive <- result < 0
            if alive then stack.Add rock
        stack.ToArray()
