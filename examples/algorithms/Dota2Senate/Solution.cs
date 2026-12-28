/// <summary>LeetCode 649. Schedule surviving senators one round after their current turn.</summary>
public class Solution
{
    /// <summary>The earlier of the two heads gets to ban the other.</summary>
    internal static bool RadiantActs(int r, int d) =>
        r < d;

    /// <summary>Compare the two earliest opponents. Only the first gets another turn.</summary>
    public string PredictPartyVictory(string senate)
    {
        var radiant = new Queue<int>();
        var dire = new Queue<int>();
        for (int i = 0; i < senate.Length; ++i)
            (senate[i] == 'R' ? radiant : dire).Enqueue(i);
        while (radiant.Count > 0 && dire.Count > 0)
        {
            int r = radiant.Dequeue(), d = dire.Dequeue();
            (RadiantActs(r, d) ? radiant : dire).Enqueue(Next(r, d, senate.Length));
        }
        return radiant.Count > 0 ? "Radiant" : "Dire";
    }

    /// <summary>The winner keeps the same seat in the next round.</summary>
    internal static int Next(int r, int d, int seats) => Math.Min(r, d) + seats;
}
