namespace LeetCode.Dota2Senate

open System
open System.Collections.Generic

/// LeetCode 649. Schedule surviving senators one round after their current turn.
type Solution() =
    /// The earlier of the two heads gets to ban the other.
    static member internal RadiantActs(r: int, d: int) =
        r < d

    /// The earlier senator bans the other and returns one round later.
    static member internal Next(r: int, d: int, seats: int) = min r d + seats

    /// At each step the two queues contain live turns in chronological order.
    member _.PredictPartyVictory(senate: string) =
        let radiant, dire = Queue<int>(), Queue<int>()
        for i in 0 .. senate.Length - 1 do
            (if senate[i] = 'R' then radiant else dire).Enqueue i
        while radiant.Count > 0 && dire.Count > 0 do
            let r, d = radiant.Dequeue(), dire.Dequeue()
            (if Solution.RadiantActs(r, d) then radiant else dire).Enqueue(Solution.Next(r, d, senate.Length))
        if radiant.Count > 0 then "Radiant" else "Dire"
