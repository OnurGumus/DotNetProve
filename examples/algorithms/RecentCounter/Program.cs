var random = new Random(933);
foreach (int step in new[] { 1, 2, 3000, 3001, 0 })
{
    var counter = new RecentCounter();
    var calls = new List<int>();
    int t = 0;
    for (int i = 0; i < 10000; ++i)
    {
        t += step == 0 ? random.Next(1, 2000) : step;
        calls.Add(t);
        int result = counter.Ping(t);
        if (result != calls.AsEnumerable().Reverse().TakeWhile(x => t - x <= 3000).Count())
            throw new Exception($"Incorrect count at {t}");
    }
}
Console.WriteLine("Number of Recent Calls passed.");
