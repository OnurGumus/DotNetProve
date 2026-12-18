var solution = new Solution();
var random = new Random(3917);
int cases = 0;
void Check<T>(T? root, Func<T, IReadOnlyList<T?>> children, Func<T?, T?> mirror) where T : class
{
    var before = new Dictionary<T, T?[]>(ReferenceEqualityComparer.Instance);
    void Capture(T? node)
    {
        if (node == null) return;
        var original = children(node).ToArray();
        before.Add(node, original);
        foreach (var child in original) Capture(child);
    }
    Capture(root);
    for (int pass = 1; pass <= 2; pass++)
    {
        if (!ReferenceEquals(root, mirror(root))) throw new Exception("Changed root");
        foreach (var (parent, slots) in before)
        {
            var now = children(parent);
            if (slots.Length != now.Count) throw new Exception("Changed child count");
            for (int i = 0; i < now.Count; i++)
                if (!ReferenceEquals(now[i], slots[pass == 1 ? now.Count - 1 - i : i]))
                    throw new Exception("Wrong child identity or order");
        }
    }
    cases++;
}
void Test(ArrayNode? a, ListNode? b)
{
    Check(a, p => p.Children, solution.Mirror);
    Check(b, p => p.Children, solution.Mirror);
}
(ArrayNode?, ListNode?) RandomTree(int depth)
{
    if (random.Next(3) == 0) return (null, null);
    int n = depth == 0 ? 0 : random.Next(6);
    var a = new ArrayNode { Children = new ArrayNode?[n] };
    var b = new ListNode();
    for (int i = 0; i < n; i++)
    {
        var (childA, childB) = RandomTree(depth - 1);
        a.Children[i] = childA;
        b.Children.Add(childB);
    }
    return (a, b);
}
Test(null, null);
Test(new(), new());
for (int i = 0; i < 3000; i++)
{
    var (a, b) = RandomTree(6);
    Test(a, b);
}
var deepA = new ArrayNode();
var deepB = new ListNode();
for (int i = 0; i < 1000; i++)
{
    deepA = new() { Children = [null, deepA] };
    deepB = new() { Children = [null, deepB] };
}
Test(deepA, deepB);
var wideA = new ArrayNode { Children = new ArrayNode?[100000] };
var wideB = new ListNode();
for (int i = 0; i < wideA.Children.Length; i++)
{
    if (i % 3 != 0) wideA.Children[i] = new();
    wideB.Children.Add(i % 3 == 0 ? null : new());
}
Test(wideA, wideB);
Console.WriteLine($"{cases} trees checked by identity after one and two reversals");
