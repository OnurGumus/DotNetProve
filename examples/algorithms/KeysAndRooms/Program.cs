var solver = new Solution();
// All directed graphs on four vertices, including loops.
for (int mask = 0; mask < 65536; ++mask)
{
    var rooms = Enumerable.Range(0, 4).Select(i => (IList<int>)Enumerable.Range(0, 4)
        .Where(j => (mask & (1 << (4*i+j))) != 0).ToArray()).ToArray();
    int reachable = 1;
    for (int pass = 0; pass < 3; pass++)
        for (int i = 0; i < 4; i++)
            if ((reachable & (1 << i)) != 0) reachable |= (mask >> (4*i)) & 15;
    if (solver.CanVisitAllRooms(rooms) != (reachable == 15)) throw new Exception($"{mask}");
}
Console.WriteLine("Keys and Rooms passed.");
