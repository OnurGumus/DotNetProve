var solution = new Solution();
int cases = 0;
void Check(Quad? root)
{
    var before = new Dictionary<Quad, Quad?[]>();
    void Capture(Quad? p)
    {
        if (p == null) return;
        before.Add(p, [p.NW, p.NE, p.SE, p.SW]);
        foreach (var child in before[p]) Capture(child);
    }
    Capture(root);
    for (int turn = 1; turn <= 4; turn++)
    {
        if (!ReferenceEquals(solution.RotateClockwise(root), root))
            throw new Exception("Root identity changed");
        foreach (var (p, original) in before)
        {
            Quad?[] now = [p.NW, p.NE, p.SE, p.SW];
            for (int i = 0; i < 4; i++)
                if (!ReferenceEquals(now[(i + turn) % 4], original[i]))
                    throw new Exception($"Incorrect child after {turn} turns");
        }
    }
    cases++;
}

Quad Build(int bits)
{
    var p = new Quad();
    var children = new Quad?[4];
    for (int i = 0; i < 4; i++)
    {
        int mask = (bits >> (4 * i)) & 15;
        if (mask == 0) continue;
        children[i] = new Quad
        {
            NW = (mask & 1) != 0 ? new() : null, NE = (mask & 2) != 0 ? new() : null,
            SE = (mask & 4) != 0 ? new() : null, SW = (mask & 8) != 0 ? new() : null
        };
    }
    (p.NW, p.NE, p.SE, p.SW) = (children[0], children[1], children[2], children[3]);
    return p;
}

Check(null);
Check(new Quad());
for (int mask = 1; mask <= 65535; mask++) Check(Build(mask));
var chain = new Quad();
for (int i = 0; i < 1024; i++) chain = new Quad { SE = chain };
Check(chain);
Console.WriteLine($"{cases} trees checked by identity after each of four rotations");
