namespace LeetCode.KeysAndRooms

open System
open System.Collections.Generic

/// LeetCode 841. Mark a room as soon as a key makes it reachable.
type Solution() =
    /// Every room left unmarked when the stack empties is unreachable.
    member _.CanVisitAllRooms(rooms: IList<IList<int>>) =
        let seen = Array.zeroCreate<bool> rooms.Count
        let work = Stack<int>()
        work.Push 0
        seen[0] <- true
        let mutable left = rooms.Count - 1
        while work.Count > 0 do
            let keys = rooms[work.Pop()]
            let mutable i = 0
            while i < keys.Count do
                let key = keys[i]
                if not seen[key] then
                    seen[key] <- true
                    work.Push key
                    left <- left - 1
                i <- i + 1
        left = 0
