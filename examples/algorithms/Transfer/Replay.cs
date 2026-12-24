using System.Text.Json;
using static Algorithms;
using static Proof;

static class Replay
{
    sealed class Stats
    {
        public int Cases { get; set; }
        public int Failures { get; set; }
        public string? First { get; set; }
    }

    static readonly Dictionary<string, Stats> results = new();
    static readonly int[] values = [0, 1, -1, 2, -2, 4, 10, 20, 24, 100, 400, 255, 256, int.MinValue, int.MaxValue];

    static void Test(string name, string input, Func<bool> check)
    {
        if (!results.TryGetValue(name, out var stats)) results[name] = stats = new();
        stats.Cases++;
        try { if (check()) return; }
        catch (Exception ex) { input += $" ({ex.GetType().Name})"; }
        stats.Failures++;
        stats.First ??= input;
    }

    static string Show(IEnumerable<int> a) => "[" + string.Join(",", a) + "]";

    static IEnumerable<int[]> Words(int n)
    {
        if (n == 0) { yield return []; yield break; }
        foreach (var p in Words(n - 1))
            foreach (var x in new[] { -1, 0, 1 }) yield return [.. p, x];
    }

    static void Arithmetic()
    {
        foreach (int x in values)
        {
            Test(nameof(NormalizeHour), $"{x}", () => CheckNormalizeHour(x));
            Test(nameof(IsLeap), $"{x}", () => CheckIsLeap(x));
            Test(nameof(LowestBit), $"{x}", () => CheckLowestBit(x));
            Test(nameof(ByteOrder), $"{x}", () => CheckByteOrder(x));
            Test(nameof(RoundedQuarter), $"{x}", () => CheckRoundedQuarter(x));
            foreach (int y in values)
            {
                Test(nameof(SignCompare), $"{x},{y}", () => CheckSignCompare(x, y));
                Test(nameof(SaturatingDifference), $"{x},{y}", () => CheckSaturatingDifference(x, y));
                Test(nameof(LatticePoints), $"{x},{y}", () => CheckLatticePoints(x, y));
                Test(nameof(SameSign), $"{x},{y}", () => CheckSameSign(x, y));
                foreach (int z in values)
                foreach (int w in values)
                    Test(nameof(SecondOfFour), $"{x},{y},{z},{w}", () => CheckSecondOfFour(x, y, z, w));
            }
        }
    }

    static void Arrays(bool omitStalls)
    {
        var words = Enumerable.Range(0, 5).SelectMany(Words).ToArray();
        foreach (var a in words.Append(values).Append(values.Reverse().ToArray()).Append(new[] { 128, 255 }))
        {
            string s = Show(a);
            if (!omitStalls)
            {
                Test(nameof(FirstNegative), s, () => CheckFirstNegative(a));
                Test(nameof(InitialZeros), s, () => CheckInitialZeros(a));
            }
            foreach (int x in values)
                Test(nameof(LastDifferent), $"{s},{x}", () => CheckLastDifferent(a, x));
            Test(nameof(StrictRise), s, () => CheckStrictRise(a));
            Test(nameof(AnyHighByte), s, () => CheckAnyHighByte(a));
            Test(nameof(FirstTurnDown), s, () => CheckFirstTurnDown(a));
            Test(nameof(AlternatingSigns), s, () => CheckAlternatingSigns(a));
            Test(nameof(DisjointNeighbors), s, () => CheckDisjointNeighbors(a));
            Test(nameof(UniqueValues), s, () => CheckUniqueValues(a));
            Test(nameof(BestWindow3), s, () => CheckBestWindow3(a));
            foreach (var b in words)
            {
                Test(nameof(CommonEnd), $"{s},{Show(b)}", () => CheckCommonEnd(a, b));
                Test(nameof(SharesValue), $"{s},{Show(b)}", () => CheckSharesValue(a, b));
            }
        }
        for (int n = 0; n <= 24; n++)
        for (int missing = 0; missing <= n; missing++)
        {
            var a = Enumerable.Range(0, n + 1).Where(i => i != missing).ToArray();
            Test(nameof(MissingSlot), Show(a), () => CheckMissingSlot(a));
        }
        foreach (var a in Words(4))
            Test(nameof(CountInversions4), Show(a), () => CheckCountInversions4(a));
        foreach (var a in Words(9).Append(Enumerable.Repeat(int.MaxValue, 9).ToArray()))
        {
            Test(nameof(Symmetric3), Show(a), () => CheckSymmetric3(a));
            Test(nameof(Trace3), Show(a), () => CheckTrace3(a));
            Test(nameof(HasZeroRow), Show(a), () => CheckHasZeroRow(a));
            Test(nameof(BinaryIdentity3), Show(a), () => CheckBinaryIdentity3(a));
        }
    }

    static void Collections()
    {
        int[] small = [-1, 0, 1, 2];
        foreach (var a in Enumerable.Range(0, 4).SelectMany(Words))
        foreach (int x in small)
        foreach (int y in small)
        {
            string s = $"{Show(a)},{x},{y}";
            Dictionary<int,int> Map() => a.Distinct().ToDictionary(v => v, v => 1 - v);
            Test(nameof(TogglePair), s, () => CheckTogglePair(new(a), x, y));
            Test(nameof(FreshCount), s, () => CheckFreshCount(new(a), x, y));
            Test(nameof(PutIfLarger), s, () => CheckPutIfLarger(Map(), x, y));
            Test(nameof(PopOr), s, () => CheckPopOr(Map(), x, y));
            Test(nameof(SwapValues), s, () => CheckSwapValues(Map(), x, y));
            Test(nameof(DropIfLast), s, () => CheckDropIfLast(new(a), x, y));
            if (y == 0) Test(nameof(TailOr), $"{Show(a)},{x}", () => CheckTailOr(new(a), x));
            foreach (int k in small)
                Test(nameof(Relabel), $"{s},{k}", () => CheckRelabel(new(a), x, y, k));
        }
    }

    static void Chains(int length)
    {
        void Check(string name, Func<Link?, Link?> action, IEnumerable<int> order, bool query = false)
        {
            var nodes = Enumerable.Range(0, length).Select(_ => new Link()).ToArray();
            for (int i = 1; i < length; i++) nodes[i - 1].Next = nodes[i];
            Test(name, $"length {length}", () => {
                var p = action(nodes.FirstOrDefault());
                if (query) return p == nodes.ElementAtOrDefault(order.Single());
                foreach (int k in order)
                {
                    if (p != nodes[k]) return false;
                    p = p.Next;
                }
                return p == null;
            });
        }
        var ids = Enumerable.Range(0, length).ToArray();
        Check(nameof(DropLast), DropLast, ids.Where(i => i + 1 < length));
        Check(nameof(DropSecond), DropSecond, ids.Where(i => i != 1));
        Check(nameof(SwapEnds), SwapEnds, ids.Select(i => i == 0 ? length - 1 : i == length - 1 ? 0 : i));
        Check(nameof(ReverseThree), ReverseThree, ids.Select(i => i < 3 ? Math.Min(length, 3) - i - 1 : i));
        Check(nameof(OddPositions), OddPositions, ids.Where(i => i % 2 == 0));
        Check(nameof(SecondToEnd), SecondToEnd, ids.OrderBy(i => i == 1));
        Check(nameof(Penultimate), Penultimate, [length - 2], true);
        Check(nameof(ThirdFromStart), ThirdFromStart, [2], true);
    }

    static IEnumerable<Tree?> Shapes(int n)
    {
        if (n == 0) { yield return null; yield break; }
        for (int i = 0; i < n; i++)
        foreach (var l in Shapes(i))
        foreach (var r in Shapes(n - i - 1))
        foreach (var x in new[] { -1, 0, 1 })
            yield return new Tree { Key = x, L = l, R = r };
    }

    static void Trees(Tree? tree)
    {
        static string Shape(Tree? t) => t == null ? "." : $"{t.Key}({Shape(t.L)},{Shape(t.R)})";
        string s = Shape(tree);
        var nodes = new List<Tree>();
        var pending = new Queue<Tree>();
        if (tree != null) pending.Enqueue(tree);
        while (pending.TryDequeue(out var t))
        {
            nodes.Add(t);
            if (t.L != null) pending.Enqueue(t.L);
            if (t.R != null) pending.Enqueue(t.R);
        }
        foreach (int x in new[] { -1, 0, 1, 2 })
            Test(nameof(AllAtLeast), $"{s},{x}", () => AllAtLeast(tree, x) == nodes.All(p => p.Key >= x));
        Test(nameof(LargestKey), s, () => LargestKey(tree) == nodes.Select(p => p.Key).DefaultIfEmpty(int.MinValue).Max());
        Test(nameof(FullBranches), s, () => FullBranches(tree) == nodes.All(p => (p.L == null) == (p.R == null)));
        Test(nameof(LeafCount), s, () => LeafCount(tree) == nodes.Count(p => p.L == null && p.R == null));

        // Clone before writing. Assign increasing keys to every binary shape.
        int rank = 0;
        Tree? Ordered(Tree? p) => p == null ? null : new Tree { L = Ordered(p.L), Key = rank++, R = Ordered(p.R) };
        Test(nameof(PromoteRight), s, () => {
            var result = PromoteRight(Ordered(tree));
            var seen = new HashSet<Tree>();
            int next = 0;
            bool Visit(Tree? p) => p == null || seen.Add(p) && Visit(p.L) && p.Key == next++ && Visit(p.R);
            return Visit(result) && next == rank;
        });
    }

    static void Ternary()
    {
        // Every path through depth three, plus each possible root arity.
        for (int n = -8; n < 27; n++)
        {
            var root = new Tree();
            var p = root;
            if (n < 0)
            {
                if ((-n & 1) != 0) p.L = new();
                if ((-n & 2) != 0) p.M = new();
                if ((-n & 4) != 0) p.R = new();
            }
            else for (int i = n, d = 0; d < 3; d++, i /= 3)
            {
                var child = new Tree();
                if (i % 3 == 0) p.L = child;
                else if (i % 3 == 1) p.M = child;
                else p.R = child;
                p = child;
            }
            var old = new Dictionary<Tree, (Tree?, Tree?, Tree?)>();
            void Save(Tree? t)
            {
                if (t == null) return;
                old[t] = (t.R, t.M, t.L);
                Save(t.L); Save(t.M); Save(t.R);
            }
            Save(root);
            Test(nameof(FoldOuter), $"shape {n}", () =>
                FoldOuter(root) == root && old.All(e => e.Value == (e.Key.L, e.Key.M, e.Key.R)));
        }
        Test(nameof(FoldOuter), "null", () => FoldOuter(null) == null);
    }

    static void Main(string[] args)
    {
        if (args is ["stall", var name])
        {
            Console.WriteLine("ready");
            Console.WriteLine(name == nameof(FirstNegative) ? FirstNegative([0]) : InitialZeros([0]));
            return;
        }
        Arithmetic();
        Arrays(args is ["FaultB"]);
        Collections();
        for (int n = 0; n <= 40; n++) Chains(n);
        foreach (var t in Enumerable.Range(0, 5).SelectMany(Shapes)) Trees(t);
        Ternary();
        Console.WriteLine(JsonSerializer.Serialize(results));
    }
}
