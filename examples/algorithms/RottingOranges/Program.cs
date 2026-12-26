// Compare the queue with simultaneous updates from an immutable previous minute.
for (int mask = 0; mask < 19683; ++mask)
{
    var a = Enumerable.Range(0, 9).Select(i => mask / (int)Math.Pow(3, i) % 3).ToArray();
    var grid = a.Chunk(3).ToArray();
    int minutes = 0;
    while (a.Contains(1))
    {
        var next = (int[])a.Clone();
        for (int i = 0; i < a.Length; i++)
            for (int j = 0; j < a.Length; j++)
                if (a[i] == 1 && a[j] == 2 && Math.Abs(i/3-j/3) + Math.Abs(i%3-j%3) == 1)
                    next[i] = 2;
        if (next.SequenceEqual(a)) { minutes = -1; break; }
        a = next;
        minutes++;
    }
    if (new Solution().OrangesRotting(grid) != minutes || !grid.SelectMany(row => row).SequenceEqual(a))
        throw new Exception($"Grid {mask}");
}
Console.WriteLine("Rotting Oranges passed.");
