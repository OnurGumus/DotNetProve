module LeetCode.KeysAndRooms.Proof

open System
open System.Collections.Generic

[<Prove; NoThrow; NoOverflow>]
let AllReachable (edges: IList<IList<int>>) =
    Prove.Assume(Prove.AdjacencyLists(edges, 1000))
    Solution().CanVisitAllRooms(edges) = Prove.ReachesAll(edges, 0)
