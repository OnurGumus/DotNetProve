namespace LeetCode.KeysAndRooms

open System
open System.Collections.Generic

/// LeetCode 841. Mark a room as soon as a key makes it reachable.
type Solution() =
    /// Only the first key to a room schedules it for exploration.
    static member internal Discover(seen: bool[], room: int) =
        let fresh = not seen[room]
        seen[room] <- true
        fresh

    /// Only a decrease schedules new work.
    static member internal Unlock(seen: bool[], key: int, left: int) =
        if Solution.Discover(seen, key) then left - 1 else left

    /// Every room left unmarked when the stack empties is unreachable.
    member _.CanVisitAllRooms(rooms: IList<IList<int>>) =
        let seen = Array.zeroCreate<bool> rooms.Count
        let work = Stack<int>()
        work.Push 0
        seen[0] <- true
        let mutable left = rooms.Count - 1
        while work.Count > 0 do
            let room = work.Pop()
            for key in rooms[room] do
                let remaining = Solution.Unlock(seen, key, left)
                if remaining <> left then work.Push key
                left <- remaining
        left = 0
