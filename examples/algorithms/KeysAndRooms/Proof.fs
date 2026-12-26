module LeetCode.KeysAndRooms.Proof

open System

/// Only the selected room becomes reachable, and a second key never schedules it again.
[<Prove; NoThrow; NoOverflow>]
let FirstKey (seen: bool[]) (room: int) (i: int) =
    Prove.Assume(0 <= room && room < seen.Length && seen.Length <= 1000)
    Prove.Assume(0 <= i && i < seen.Length)
    let old, fresh = seen[i], not seen[room]
    let first = Solution.Discover(seen, room)
    first = fresh && seen[room] && (i = room || seen[i] = old) &&
        not (Solution.Discover(seen, room))
