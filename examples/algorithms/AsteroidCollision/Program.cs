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
// One arrival consumes the entire stack, ending in a tie.
int[] chain = Enumerable.Repeat(1, 10000).ToArray();
chain[0] = 1000;
chain[^1] = -1000;
if (solver.AsteroidCollision(chain).Length != 0) throw new Exception("Tie after a long chain");
if (!solver.AsteroidCollision(new[] { -1000, 1000 }).SequenceEqual(new[] { -1000, 1000 }))
    throw new Exception("Moving apart");
Console.WriteLine("Asteroid Collision passed.");
