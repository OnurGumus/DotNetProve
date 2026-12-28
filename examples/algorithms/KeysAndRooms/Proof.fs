module LeetCode.KeysAndRooms.Proof

open System
open System.Collections.Generic

/// Only the selected room becomes reachable, and a second key never schedules it again.
[<Prove; NoThrow; NoOverflow>]
let FirstKey (seen: bool[]) (room: int) (i: int) =
    Prove.Assume(0 <= room && room < seen.Length && seen.Length <= 1000)
    Prove.Assume(0 <= i && i < seen.Length)
    let old, fresh = seen[i], not seen[room]
    let first = Solution.Discover(seen, room)
    first = fresh && seen[room] && (i = room || seen[i] = old) &&
        not (Solution.Discover(seen, room))

/// Conserve the partition into processed, pending and locked rooms at each key.
[<Prove; NoThrow; NoOverflow>]
let WorkPartition (seen: bool[]) (key: int) (processed: int) (pending: int) (left: int) =
    Prove.Assume(0 <= key && key < seen.Length && seen.Length <= 1000)
    Prove.Assume(0 <= processed && processed <= seen.Length && 0 <= pending && pending <= seen.Length)
    Prove.Assume(processed + pending >= 1 && left = seen.Length - processed - pending && left >= 0)
    Prove.Assume(seen[key] || left > 0)
    let fresh = not seen[key]
    let remaining = Solution.Unlock(seen, key, left)
    let queued = pending + (if remaining <> left then 1 else 0)
    seen[key] && ((remaining <> left) = fresh) && remaining >= 0 &&
        processed + queued + remaining = seen.Length &&
        ((remaining = 0) = (processed + queued = seen.Length))

[<Prove; NoThrow; NoOverflow>]
let ReachAll (graph: IList<IList<int>>) =
    Prove.Assume(Prove.IsAdjacencyList(graph, 1000))
    Solution().CanVisitAllRooms(graph) = (Prove.ReachableFrom(graph, 0).Count = graph.Count)
