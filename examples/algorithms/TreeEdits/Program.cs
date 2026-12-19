var random = new Random(452);
int checks = 0;

Node? Tree(int depth)
{
    if (random.Next(4) == 0) return null;
    var node = new Node();
    int count = depth == 0 ? 0 : random.Next(5);
    for (int i = 0; i < count; i++) node.Children.Add(Tree(depth - 1));
    return node;
}

void Check(Node? root, int index, Node? child, string edit)
{
    var snapshot = new Dictionary<Node, Node?[]>(ReferenceEqualityComparer.Instance);
    void Capture(Node? node)
    {
        if (node == null) return;
        snapshot.Add(node, node.Children.ToArray());
        foreach (var next in node.Children) Capture(next);
    }
    Capture(root);
    Capture(child);
    switch (edit)
    {
        case "insert": TreeEditor.Insert(root, index, child); break;
        case "remove": TreeEditor.Remove(root, index); break;
        case "replace": TreeEditor.Replace(root, index, child); break;
        case "prune": TreeEditor.Prune(root, index); break;
        default: throw new ArgumentException(nameof(edit));
    }

    var visited = new HashSet<Node>(ReferenceEqualityComparer.Instance);
    void Validate(Node? node, bool inResult)
    {
        if (node == null) return;
        if (!visited.Add(node)) throw new Exception("Cycle or shared node");
        var before = snapshot[node];
        IEnumerable<Node?> expected = before;
        if (inResult && (node == root || edit == "prune") && index >= 0 && index <= before.Length)
        {
            expected = edit switch
            {
                "insert" => before.Take(index).Append(child).Concat(before.Skip(index)),
                "replace" => before.Select((item, i) => i == index ? child : item),
                _ => before.Where((_, i) => i != index)
            };
        }
        if (!node.Children.SequenceEqual(expected, ReferenceEqualityComparer.Instance))
            throw new Exception($"Wrong child identity or order after {edit} at {index}");
        foreach (var next in node.Children) Validate(next, inResult);
    }
    Validate(root, true);
    if (child != null && !visited.Contains(child)) Validate(child, false);
    checks++;
}

foreach (string edit in new[] { "insert", "remove", "replace", "prune" })
{
    for (int k = 0; k < 2500; k++)
    {
        var root = Tree(5);
        int n = root?.Children.Count ?? 0;
        int[] indices = [int.MinValue, -1, 0, n / 2, n - 1, n, n + 1, int.MaxValue];
        Check(root, indices[k % indices.Length], Tree(2), edit);
    }
    var wide = new Node();
    for (int i = 0; i < 100000; i++) wide.Children.Add(i % 3 == 0 ? null : new Node());
    Check(wide, 50000, new Node(), edit);
    var deep = new Node();
    for (int i = 0; i < 1000; i++) deep = new Node { Children = [deep, new Node()] };
    Check(deep, 1, new Node(), edit);
}
Console.WriteLine($"{checks} structural edits checked by reference identity");
