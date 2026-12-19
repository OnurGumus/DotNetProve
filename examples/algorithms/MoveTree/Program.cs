int checkedMoves = 0;

void Check(Node[] nodes, Node? p, int i, Node? q, int j)
{
    var snapshot = nodes.ToDictionary(x => x, x => x.Children.ToArray());
    // Determine ancestry independently by walking upward from the destination.
    var parents = new Dictionary<Node, Node>();
    foreach (var (node, children) in snapshot)
        foreach (var child in children)
            if (child != null) parents.Add(child, node);

    bool legal = p != null && q != null && i >= 0 && i < snapshot[p].Length &&
        j >= 0 && j <= snapshot[q].Length - (p == q ? 1 : 0);
    Node? selected = legal ? snapshot[p!][i] : null;
    for (var ancestor = q; ancestor != null; ancestor = parents.GetValueOrDefault(ancestor))
        if (ancestor == selected) legal = false;

    TreeEditor.Move(p, i, q, j);

    foreach (var (node, old) in snapshot)
    {
        var expected = old.AsEnumerable();
        if (legal && node == p) expected = expected.Where((_, k) => k != i);
        if (legal && node == q) expected = expected.Take(j).Append(selected).Concat(expected.Skip(j));
        if (!node.Children.SequenceEqual(expected, ReferenceEqualityComparer.Instance))
            throw new Exception($"Unexpected change moving slot {i} to {j}");
        node.Children = old.ToList();
    }
    checkedMoves++;
}

var nodes = Enumerable.Range(0, 8).Select(_ => new Node()).ToArray();
nodes[0].Children = [nodes[1], null, nodes[2]];
nodes[1].Children = [nodes[3], nodes[4]];
nodes[3].Children = [nodes[5]];
nodes[6].Children = [nodes[7], null];
int[] indices = [int.MinValue, -1, 0, 1, 2, 3, 4, int.MaxValue];
foreach (var p in nodes.Cast<Node?>().Append(null))
foreach (var q in nodes.Cast<Node?>().Append(null))
foreach (int i in indices)
foreach (int j in indices)
    Check(nodes, p, i, q, j);

var chain = Enumerable.Range(0, 1025).Select(_ => new Node()).ToArray();
for (int i = 1; i < chain.Length; i++) chain[i - 1].Children.Add(chain[i]);
Check(chain, chain[0], 0, chain[^1], 0);
Check(chain, chain[^2], 0, chain[0], 1);
var wide = new Node();
wide.Children.AddRange(Enumerable.Repeat<Node?>(null, 100_000));
wide.Children[^1] = chain[0];
Check([wide, .. chain], wide, 99_999, wide, 0);
Check([wide, .. chain], wide, 99_999, chain[^1], 0);
Console.WriteLine($"Checked {checkedMoves:N0} moves by reference.");
