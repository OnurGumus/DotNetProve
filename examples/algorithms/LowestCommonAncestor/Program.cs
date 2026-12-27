var random = new Random(701);
var solution = new Solution();
for (int n = 1; n <= 160; ++n)
{
    // Attach each new node to a random free child position.
    var nodes = Enumerable.Range(0, n).Select(i => new TreeNode(i)).ToArray();
    var root = nodes[0];
    var paths = new Dictionary<TreeNode, TreeNode[]> { [root] = new[] { root } };
    var free = new List<(TreeNode, bool)> { (root, true), (root, false) };
    foreach (var node in nodes.Skip(1))
    {
        int i = random.Next(free.Count);
        var (parent, left) = free[i];
        free.RemoveAt(i);
        if (left) parent.left = node;
        else parent.right = node;
        paths[node] = paths[parent].Append(node).ToArray();
        free.Add((node, true));
        free.Add((node, false));
    }
    if (n < 2) continue;
    for (int i = 0; i < 20; i++)
    {
        var p = i == 0 ? root : nodes[random.Next(n)];
        var q = nodes[random.Next(n)];
        if (q == p) q = nodes[(p.val + 1) % n];
        var expected = paths[p].Intersect(paths[q]).Last();
        if (solution.LowestCommonAncestor(root, p, q) != expected) throw new Exception();
    }
}
// Equal payloads must not merge distinct nodes. The shared ancestor
// of these two leaves is strictly below the root.
var a = new TreeNode(7);
var b = new TreeNode(7);
var split = new TreeNode(7, a, b);
if (!ReferenceEquals(solution.LowestCommonAncestor(new TreeNode(7, split), a, b), split))
    throw new Exception("Compared values instead of identities");
var leaf = new TreeNode(0);
var chain = leaf;
for (int i = 1; i < 100000; i++) chain = new TreeNode(i, chain);
if (!ReferenceEquals(solution.LowestCommonAncestor(chain, leaf, chain), chain))
    throw new Exception("Deep tree");
Console.WriteLine("Lowest Common Ancestor of a Binary Tree passed.");
