var random = new Random(701);
var solution = new Solution();
for (int n = 1; n <= 160; ++n)
{
    // Attach each new node to a random free child position.
    var nodes = Enumerable.Range(0, n).Select(i => new TreeNode(random.Next(-5, 6))).ToArray();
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
    TreeNode Copy(TreeNode a) =>
        a.left == null && a.right == null ? new TreeNode(a.val) :
        new TreeNode(99, a.left == null ? null : Copy(a.left), a.right == null ? null : Copy(a.right));
    var other = Copy(root);
    if (!solution.LeafSimilar(root, other)) throw new Exception();
    var leaf = other;
    while (leaf.left != null || leaf.right != null) leaf = (leaf.right ?? leaf.left)!;
    leaf.val++;
    if (solution.LeafSimilar(root, other)) throw new Exception();
}

var a = new TreeNode(1, new TreeNode(2), new TreeNode(3));
var b = new TreeNode(0, new TreeNode(4, a.left), new TreeNode(7, a.right));
if (!solution.LeafSimilar(a, b) || solution.LeafSimilar(a, a.left!)) throw new Exception();
if (solution.LeafSimilar(a, new TreeNode(1, a.right, a.left))) throw new Exception();
var same = new TreeNode(8, new TreeNode(4), new TreeNode(4));
if (!solution.LeafSimilar(same, same) || solution.LeafSimilar(same, same.left!))
    throw new Exception("shared root or lost duplicate");
Console.WriteLine("Leaf-Similar Trees passed.");
