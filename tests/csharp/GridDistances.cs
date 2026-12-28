using System.Collections.Generic;
using System.Linq;

static class GridDistances
{
    // Send a signal from every transmitter (9) through relay sites (-3).
    // Try horizontal moves first, with the mark update in the local function.
    static int Coverage(int[][] map)
    {
        int height = map.Length, width = map[0].Length;
        int waiting = 0, delay = 0;
        var pending = new Queue<(int, int, int)>();
        for (int y = 0; y < height; y++)
            for (int x = 0; x < width; x++)
                if (map[y][x] == 9) pending.Enqueue((y, x, 0));
                else if (map[y][x] == -3) waiting++;

        void Send(int y, int x, int hop)
        {
            if (x < 0 || x >= width || y < 0 || y >= height || map[y][x] != -3) return;
            map[y][x] = 9;
            pending.Enqueue((y, x, hop));
            delay = hop;
            --waiting;
        }

        while (pending.TryDequeue(out var site))
        {
            var (y, x, d) = site;
            Send(y, x + 1, d + 1);
            Send(y, x - 1, d + 1);
            Send(y + 1, x, d + 1);
            Send(y - 1, x, d + 1);
        }
        return waiting > 0 ? -1 : delay;
    }

    [Prove, NoThrow, NoOverflow]
    static bool RelayDelay(int[][] map)
    {
        Prove.Assume(Prove.Rectangular(map, 50, 80));
        Prove.Assume(Prove.DisjointRows(map));
        var relays = Prove.Cells(map, -3);
        var hops = Prove.Distances(Prove.Cells(map, 9), relays, relays, Adjacency.Orthogonal);
        int expected = Enumerable.Contains(hops, -1) ? -1 : hops.DefaultIfEmpty(0).Max();
        return Coverage(map) == expected;
    }

    [ProveFails("wrong distance")]
    static bool ReversedSources(int[][] map)
    {
        Prove.Assume(Prove.Rectangular(map, 50, 80));
        Prove.Assume(Prove.DisjointRows(map));
        var relays = Prove.Cells(map, 9);
        var hops = Prove.Distances(Prove.Cells(map, -3), relays, relays, Adjacency.Orthogonal);
        int expected = Enumerable.Contains(hops, -1) ? -1 : hops.DefaultIfEmpty(0).Max();
        return Coverage(map) == expected;
    }

    [ProveFails("skipped: unsupported distance comparison")]
    static bool SharedRelayRows(int[][] map)
    {
        Prove.Assume(Prove.Rectangular(map, 50, 80));
        var relays = Prove.Cells(map, -3);
        var hops = Prove.Distances(Prove.Cells(map, 9), relays, relays, Adjacency.Orthogonal);
        int expected = Enumerable.Contains(hops, -1) ? -1 : hops.DefaultIfEmpty(0).Max();
        return Coverage(map) == expected;
    }
}
