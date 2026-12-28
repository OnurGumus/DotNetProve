namespace LeetCode.AsteroidCollision

open System

/// LeetCode 735. Only a right mover followed by a left mover can collide.
type Solution() =
    /// Only an adjacent pair moving toward each other needs another reduction.
    static member internal Collides(top: int, rock: int) =
        top > 0 && rock < 0

    /// Opposite signs let one addition compare both magnitudes without taking abs.
    static member internal Duel(older: int, incoming: int) = older + incoming

    /// Pop the smaller right movers, then settle a possible tie at the boundary.
    member _.AsteroidCollision(asteroids: int[]) =
        let stack = Array.zeroCreate<int> asteroids.Length
        let mutable n = 0
        let mutable i = 0
        while i < asteroids.Length do
            let rock = asteroids[i]
            while n > 0 && stack[n - 1] > 0 && stack[n - 1] < -rock do
                n <- n - 1
            if n = 0 || not (Solution.Collides(stack[n - 1], rock)) then
                stack[n] <- rock
                n <- n + 1
            elif Solution.Duel(stack[n - 1], rock) = 0 then
                n <- n - 1
            i <- i + 1
        stack.AsSpan(0, n).ToArray()
