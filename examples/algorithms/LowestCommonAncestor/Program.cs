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
// The chosen subtree and its sibling have identical values.
var first = new TreeNode(7);
var second = new TreeNode(7);
var common = new TreeNode(7, first, second);
var top = new TreeNode(7, new TreeNode(7), common);
if (solution.LowestCommonAncestor(top, first, second) != common ||
    solution.LowestCommonAncestor(top, first, common) != common) throw new Exception();
Console.WriteLine("Lowest Common Ancestor of a Binary Tree passed.");
