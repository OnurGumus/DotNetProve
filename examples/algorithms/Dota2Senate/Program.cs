var solution = new Solution();
for (int n = 1; n <= 12; n++)
for (int mask = 0; mask < 1 << n; mask++)
{
    string s = new(Enumerable.Range(0, n).Select(i => (mask & (1 << i)) == 0 ? 'R' : 'D').ToArray());
    var order = s.ToList();
    while (order.FindIndex(c => c != order[0]) is int victim && victim >= 0)
    {
        order.RemoveAt(victim);
        order.Add(order[0]);
        order.RemoveAt(0);
    }
    if (solution.PredictPartyVictory(s) != (order[0] == 'R' ? "Radiant" : "Dire"))
        throw new Exception(s);
}
Console.WriteLine("Dota2 Senate passed.");
