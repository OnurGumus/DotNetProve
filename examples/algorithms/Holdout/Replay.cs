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
    static readonly int[] Values = [int.MinValue, int.MinValue + 1, -2, -1, 0, 1, 2, int.MaxValue - 1, int.MaxValue];

    static void Test(string name, string input, Func<bool> check)
    {
        if (!Results.TryGetValue(name, out var stats)) Results[name] = stats = new Stats();
        stats.Cases++;
        try { if (check()) return; }
        catch (Exception ex) { input += $" ({ex.GetType().Name})"; }
        stats.Failures++;
        stats.Witness ??= input;
    }

    static IEnumerable<int[]> Words(int n)
    {
        if (n == 0) { yield return []; yield break; }
        foreach (var prefix in Words(n - 1))
            foreach (var x in new[] { -1, 0, 1 }) yield return [.. prefix, x];
    }

    static string Show(int[] a) => "[" + string.Join(",", a) + "]";

    static void Arrays(int[] a)
    {
        var input = Show(a);
        Test(nameof(FirstRepeat), input, () => FirstRepeat(a) ==
            Enumerable.Range(0, a.Length).FirstOrDefault(i => i > 0 && a[i - 1] == a[i], -1));
        Test(nameof(LastMin), input, () => LastMin(a) == (a.Length == 0 ? -1 : Array.LastIndexOf(a, a.Min())));
        if (a.SequenceEqual(a.OrderDescending()))
            foreach (int key in Values)
                Test(nameof(DescendingCut), $"{input}, {key}", () => DescendingCut(a, key) == a.Count(x => x > key));
        Test(nameof(Valley), input, () => {
            int k = Valley(a);
            if (a.Length == 0) return k == -1;
            return k >= 0 && k < a.Length && a[k] == a.Skip(Math.Max(0, k - 1)).Take(k == 0 ? 2 : 3).Min();
        });
        Test(nameof(LastZero), input, () => LastZero(a) == Array.LastIndexOf(a, 0));
        Test(nameof(Palindrome), input, () => Palindrome(a) == a.SequenceEqual(a.Reverse()));
        Test(nameof(AllEven), input, () => AllEven(a) == a.All(x => x % 2 == 0));
    }

    static void Chains(int length)
    {
        void Check(string name, Func<Link?, Link?> operation, IEnumerable<int> order)
        {
            var nodes = Enumerable.Range(0, length).Select(_ => new Link()).ToArray();
            for (int i = 1; i < length; i++) nodes[i - 1].Next = nodes[i];
            Test(name, $"length {length}", () => {
                var result = operation(nodes.FirstOrDefault());
                foreach (int i in order)
                {
                    if (result != nodes[i]) return false;
                    result = result.Next;
                }
                return result == null;
            });
        }
        var indices = Enumerable.Range(0, length);
        Check(nameof(RotateLeft), RotateLeft, indices.Select(i => (i + 1) % length));
        Check(nameof(ReverseTail), ReverseTail, indices.Select(i => i == 0 ? 0 : length - i));
        Check(nameof(RemoveFirst), RemoveFirst, indices.Where(i => i != 0));
    }

    // Preorder with a dot for each null child. Construct every labelled tree.
    static IEnumerable<(Tree? Root, string Shape)> Trees(int n)
    {
        if (n == 0) { yield return (null, "."); yield break; }
        for (int i = 0; i < n; i++)
            foreach (var left in Trees(i))
                foreach (var right in Trees(n - i - 1))
                    foreach (int key in new[] { 0, 1 })
                        yield return (new Tree { Key = key, Left = left.Root, Right = right.Root },
                            key + left.Shape + right.Shape);
    }

    static void Main()
    {
        foreach (var a in Enumerable.Range(0, 8).SelectMany(Words)) Arrays(a);
        Arrays(Values);
        Arrays(Values.Reverse().ToArray());
        var words = Enumerable.Range(0, 5).SelectMany(Words).ToArray();
        foreach (var a in words)
            foreach (var b in words)
                Test(nameof(CommonPrefix), $"{Show(a)}, {Show(b)}", () =>
                    CommonPrefix(a, b) == a.Zip(b).TakeWhile(p => p.First == p.Second).Count());
        for (int n = 0; n <= 64; n++) Chains(n);
        foreach (var t in Enumerable.Range(0, 7).SelectMany(Trees))
            foreach (int key in new[] { 0, 1, 2 })
                Test(nameof(ContainsTree), $"{t.Shape}, {key}", () =>
                    ContainsTree(t.Root, key) == t.Shape.Contains(key.ToString()));
        foreach (int a in Values)
        foreach (int b in Values)
        {
            Test(nameof(FloorMean), $"{a}, {b}", () => FloorMean(a, b) == Math.Floor(((double)a + b) / 2));
            Test(nameof(UnsignedDistance), $"{a}, {b}", () => UnsignedDistance(a, b) == Math.Abs((long)a - b));
            foreach (int c in Values)
            {
                Test(nameof(ClampEitherOrder), $"{c}, {a}, {b}", () =>
                    ClampEitherOrder(c, a, b) == Math.Clamp(c, Math.Min(a, b), Math.Max(a, b)));
                foreach (int d in Values)
                    Test(nameof(Overlap), $"{a}, {b}, {c}, {d}", () =>
                        Overlap(a, b, c, d) == Values.Any(x => a <= x && x < b && c <= x && x < d));
            }
        }
        Console.WriteLine(JsonSerializer.Serialize(Results));
    }
}
