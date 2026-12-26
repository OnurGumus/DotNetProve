var solver = new Solution();
for (int mask = 0; mask < 65536; mask++)
{
    int[] a = Enumerable.Range(0, 8).Select(i => new[] { -2, -1, 1, 2 }[(mask >> (2*i)) & 3]).ToArray();
    var row = a.ToList();
    // Resolve the rightmost collision first, independently of the stack scan.
    for (int i = row.Count - 2; i >= 0; --i)
        if (row[i] > 0 && row[i + 1] < 0)
        {
            int d = row[i].CompareTo(-row[i + 1]);
            if (d >= 0) row.RemoveAt(i + 1);
            if (d <= 0) row.RemoveAt(i);
            i = row.Count - 1;
        }
    if (!solver.AsteroidCollision(a).SequenceEqual(row)) throw new Exception(string.Join(",", a));
}
Console.WriteLine("Asteroid Collision passed.");
