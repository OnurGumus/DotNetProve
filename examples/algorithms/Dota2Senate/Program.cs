var solution = new Solution();
// Independently solve the finite game. Try every legal ban, including
// opponents far from the front, and let the next player optimize too.
var winners = new Dictionary<string, char>();
char Winner(string order)
{
    if (winners.TryGetValue(order, out char known)) return known;
    char acting = order[0];
    char winner = acting;
    for (int i = 1; i < order.Length; i++)
    {
        if (order[i] == acting) continue;
        winner = Winner(order.Remove(i, 1)[1..] + acting);
        if (winner == acting) break;
    }
    return winners[order] = winner;
}

for (int n = 1; n <= 12; n++)
for (int mask = 0; mask < 1 << n; mask++)
{
    string s = new(Enumerable.Range(0, n).Select(i => (mask & (1 << i)) == 0 ? 'R' : 'D').ToArray());
    if (solution.PredictPartyVictory(s) != (Winner(s) == 'R' ? "Radiant" : "Dire"))
        throw new Exception(s);
}
Console.WriteLine("Dota2 Senate passed.");
