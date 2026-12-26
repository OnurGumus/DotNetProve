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
                if Solution.Discover(seen, key) then
                    work.Push key
                    left <- left - 1
        left = 0
