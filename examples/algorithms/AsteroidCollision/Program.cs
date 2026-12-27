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
// One arrival removes the entire settled prefix, so a cached top
// or a single retry cannot pass this case.
int[] cascade = Enumerable.Repeat(999, 9999).Append(-1000).ToArray();
if (!solver.AsteroidCollision(cascade).SequenceEqual(new[] { -1000 }))
    throw new Exception("Incomplete collision cascade");
if (solver.AsteroidCollision([1000, -1000]).Length != 0 ||
    solver.AsteroidCollision([]).Length != 0 ||
    !solver.AsteroidCollision([-1000, 1000]).SequenceEqual(new[] { -1000, 1000 }))
    throw new Exception("Tie or diverging pair");
Console.WriteLine("Asteroid Collision passed.");
