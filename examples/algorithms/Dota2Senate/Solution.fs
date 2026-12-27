namespace LeetCode.Dota2Senate

open System
open System.Collections.Generic

/// LeetCode 649. Schedule surviving senators one round after their current turn.
type Solution() =
    /// The earlier of the two heads gets to ban the other.
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member internal RadiantActs(r: int, d: int) =
        r < d

    /// The earlier senator bans the other and returns one round later.
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member internal Next(r: int, d: int, seats: int) = min r d + seats

    /// At each step the two queues contain live turns in chronological order.
    member _.PredictPartyVictory(senate: string) =
        let radiant = Queue<int>()
        let dire = Queue<int>()
        let mutable i = 0
        while i < senate.Length do
            (if senate[i] = 'R' then radiant else dire).Enqueue i
            i <- i + 1
        while radiant.Count > 0 && dire.Count > 0 do
            let r, d = radiant.Dequeue(), dire.Dequeue()
            (if Solution.RadiantActs(r, d) then radiant else dire).Enqueue(Solution.Next(r, d, senate.Length))
        if radiant.Count > 0 then "Radiant" else "Dire"
