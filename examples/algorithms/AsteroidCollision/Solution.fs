namespace LeetCode.AsteroidCollision

open System
open System.Collections.Generic

/// LeetCode 735. Only a right mover followed by a left mover can collide.
type Solution() =
    /// Only an adjacent pair moving toward each other needs another reduction.
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member internal Collides(top: int, rock: int) =
        top > 0 && rock < 0

    /// Opposite signs let one addition compare both magnitudes without taking abs.
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member internal Duel(older: int, incoming: int) = older + incoming

    /// Keep challenging the top until the newcomer dies or can safely join the stack.
    member _.AsteroidCollision(asteroids: int[]) =
        let stack = ResizeArray<int>()
        let mutable i = 0
        while i < asteroids.Length do
            let rock = asteroids[i]
            let mutable alive = true
            while alive && stack.Count > 0 && Solution.Collides(stack[stack.Count - 1], rock) do
                let result = Solution.Duel(stack[stack.Count - 1], rock)
                if result <= 0 then stack.RemoveAt(stack.Count - 1)
                alive <- result < 0
            if alive then stack.Add rock
            i <- i + 1
        stack.ToArray()
