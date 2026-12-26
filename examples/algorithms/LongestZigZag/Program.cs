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
    int Walk(TreeNode? node, bool left) =>
        node == null ? -1 : 1 + Walk(left ? node.left : node.right, !left);
    int expected = nodes.Max(x => Math.Max(Walk(x, true), Walk(x, false)));
    if (solution.LongestZigZag(root) != expected) throw new Exception();
}

var chain = new TreeNode(0);
for (int i = 1; i < 50000; i++)
    chain = i % 2 == 0 ? new TreeNode(i, chain) : new TreeNode(i, null, chain);
if (solution.LongestZigZag(chain) != 49999) throw new Exception();
Console.WriteLine("Longest ZigZag Path in a Binary Tree passed.");
