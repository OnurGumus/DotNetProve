using System.Text.Json;
using static Algorithms;

static class Replay
{
    sealed class Stats
    {
        public int Cases { get; set; }
        public int Failures { get; set; }
        public string? Witness { get; set; }
    }

    static readonly Dictionary<string, Stats> Results = new();

    static void Test(string name, string input, Func<bool> check)
    {
        if (!Results.TryGetValue(name, out var stats)) Results[name] = stats = new Stats();
        stats.Cases++;
        try { if (check()) return; }
        catch (Exception ex) { input += $" ({ex.GetType().Name})"; }
        stats.Failures++;
        stats.Witness ??= input;
    }

    static IEnumerable<int[]> Words(int length)
    {
        if (length == 0) { yield return []; yield break; }
        foreach (var prefix in Words(length - 1))
            foreach (var n in new[] { -1, 0, 1 }) yield return [.. prefix, n];
    }

    static void Sequences(int[] a)
    {
        var input = "[" + string.Join(",", a) + "]";
        // Recreate all links before each operation. Compare references,
        // including among equal keys, and stop at the expected length.
        Link[] Chain()
        {
            var nodes = a.Select(x => new Link { Key = x }).ToArray();
            for (int i = 1; i < nodes.Length; i++) nodes[i - 1].Next = nodes[i];
            return nodes;
        }
        static bool Matches(Link? actual, IEnumerable<Link> expected)
        {
            foreach (var n in expected)
            {
                if (actual != n) return false;
                actual = actual.Next;
            }
            return actual == null;
        }
        Test(nameof(Middle), input, () => {
            var nodes = Chain();
            return Middle(nodes.FirstOrDefault()) == nodes.ElementAtOrDefault(nodes.Length / 2);
        });
        Test(nameof(SwapPairs), input, () => {
            var nodes = Chain();
            return Matches(SwapPairs(nodes.FirstOrDefault()), nodes.Chunk(2).SelectMany(pair => pair.Reverse()));
        });
        foreach (int pivot in new[] { -1, 0, 1 })
            Test(nameof(Partition), $"{input}, pivot={pivot}", () => {
                var nodes = Chain();
                var order = nodes.Where(n => n.Key < pivot).Concat(nodes.Where(n => n.Key >= pivot)).ToArray();
                return Matches(Partition(nodes.FirstOrDefault(), pivot), order);
            });
        Test(nameof(RotateOne), input, () => {
            var nodes = Chain();
            return Matches(RotateOne(nodes.FirstOrDefault()),
                nodes.Select((_, i) => nodes[(i + nodes.Length - 1) % nodes.Length]));
        });
        Test(nameof(InsertionSort), input, () => {
            var nodes = Chain();
            var left = nodes.ToHashSet();
            var n = InsertionSort(nodes.FirstOrDefault());
            foreach (var key in a.Order())
            {
                if (n == null || !left.Remove(n) || n.Key != key) return false;
                n = n.Next;
            }
            return n == null && left.Count == 0;
        });
        Test(nameof(Reverse), input, () => {
            var nodes = Chain();
            return Matches(Reverse(nodes.FirstOrDefault()), nodes.Reverse());
        });

        Test(nameof(FirstDescent), input, () => FirstDescent(a) ==
            Enumerable.Range(1, Math.Max(0, a.Length - 1)).FirstOrDefault(i => a[i-1] > a[i], -1));
        Test(nameof(RightmostMax), input, () => RightmostMax(a) ==
            (a.Length == 0 ? -1 : Array.LastIndexOf(a, a.Max())));
        Test(nameof(Peak), input, () => {
            var index = Peak(a);
            if (a.Length == 0) return index == -1;
            return (uint)index < a.Length && a[index] ==
                a.Skip(Math.Max(0, index - 1)).Take(index == 0 ? 2 : 3).Max();
        });
        if (a.SequenceEqual(a.Order()))
            foreach (int key in new[] { int.MinValue, -1, 0, 1, int.MaxValue })
                Test(nameof(LowerBound), $"{input}, key={key}", () => LowerBound(a, key) == a.Count(x => x < key));
    }

    static IEnumerable<string> Shapes(int n)
    {
        if (n == 0) { yield return "."; yield break; }
        for (int left = 0; left < n; left++)
            foreach (var a in Shapes(left))
                foreach (var b in Shapes(n - 1 - left)) yield return "x" + a + b;
    }

    static void Trees(string shape, int size)
    {
        Tree? Build()
        {
            int at = 0, next = 0;
            Tree? Read()
            {
                if (shape[at++] == '.') return null;
                return new Tree { Left = Read(), Key = 2 * next++, Right = Read() };
            }
            return Read();
        }
        var keys = Enumerable.Range(0, size).Select(i => 2 * i).ToArray();
        foreach (int key in Enumerable.Range(-1, 2 * size + 1).Append(int.MinValue).Append(int.MaxValue))
        {
            Test(nameof(Search), $"{shape}, key={key}", () => Search(Build(), key) == keys.Contains(key));
            Test(nameof(Insert), $"{shape}, key={key}", () => {
                var seen = new HashSet<Tree>();
                var order = new List<int>();
                bool Walk(Tree? n)
                {
                    if (n == null) return true;
                    if (!seen.Add(n) || !Walk(n.Left)) return false;
                    order.Add(n.Key);
                    return Walk(n.Right);
                }
                return Walk(Insert(Build(), key)) && order.SequenceEqual(keys.Append(key).Distinct().Order());
            });
        }
        static List<Tree> Snapshot(Tree? root)
        {
            var nodes = new List<Tree>();
            var todo = new Stack<Tree>();
            if (root != null) todo.Push(root);
            while (todo.TryPop(out var n))
            {
                nodes.Add(n);
                if (n.Right != null) todo.Push(n.Right);
                if (n.Left != null) todo.Push(n.Left);
            }
            return nodes;
        }
        Test(nameof(Flatten), shape, () => {
            var root = Build();
            var expected = Snapshot(root);
            Flatten(root);
            return expected.Select((node, i) => node.Left == null && node.Right == expected.ElementAtOrDefault(i + 1)).All(x => x);
        });
        Test(nameof(Mirror), shape, () => {
            var root = Build();
            var saved = Snapshot(root).ToDictionary(n => n, n => (n.Right, n.Left));
            return Mirror(root) == root && saved.All(pair => (pair.Key.Left, pair.Key.Right) == pair.Value);
        });
    }

    static Branch Parent(int size) => new() {
        Children = Enumerable.Range(0, size).Select(i => i == 2 ? null : new Branch()).ToList()
    };

    static void Children()
    {
        Test(nameof(Remove), "null, i=0", () => { Remove(null, 0); return true; });
        for (int n = 0; n <= 6; n++)
        foreach (int i in Enumerable.Range(-1, n + 2).Append(int.MinValue).Append(int.MaxValue))
        {
            Test(nameof(Remove), $"size={n}, i={i}", () => {
                var p = Parent(n);
                var before = p.Children.ToArray();
                Remove(p, i);
                return p.Children.SequenceEqual(before.Where((_, k) => k != i));
            });
            if (i < 0 || i >= n) continue;
            foreach (bool same in new[] { true, false })
            for (int j = 0; j <= (same ? n - 1 : 3); j++)
                Test(nameof(Move), $"size={n}, same={same}, i={i}, j={j}", () => {
                    var p = Parent(n);
                    var q = same ? p : Parent(3);
                    var child = p.Children[i];
                    var src = p.Children.Where((_, k) => k != i).ToArray();
                    var dst = same ? src : q.Children.ToArray();
                    var expected = dst.Take(j).Append(child).Concat(dst.Skip(j));
                    Move(p, i, q, j);
                    return (same || p.Children.SequenceEqual(src)) && q.Children.SequenceEqual(expected);
                });
        }
    }

    public static void Main()
    {
        for (int length = 0; length <= 7; length++)
            foreach (var a in Words(length)) Sequences(a);
        Sequences([int.MinValue, int.MaxValue]);
        Sequences([int.MaxValue, 0, int.MinValue]);
        Sequences([int.MinValue, int.MinValue, 0, int.MaxValue, int.MaxValue]);
        for (int size = 0; size <= 7; size++)
            foreach (var shape in Shapes(size)) Trees(shape, size);
        Children();
        int[] values = [int.MinValue, int.MinValue + 1, -2, -1, 0, 1, 2, int.MaxValue - 1, int.MaxValue];
        foreach (int a in values)
        foreach (int b in values)
        {
            Test(nameof(SaturatingAdd), $"{a}, {b}", () => SaturatingAdd(a, b) == Math.Clamp((long)a + b, int.MinValue, int.MaxValue));
            foreach (int c in values)
                Test(nameof(Median), $"{a}, {b}, {c}", () => Median(a, b, c) == new[] { a, b, c }.Order().ElementAt(1));
        }
        Console.WriteLine(JsonSerializer.Serialize(Results, new JsonSerializerOptions { WriteIndented = true }));
    }
}
