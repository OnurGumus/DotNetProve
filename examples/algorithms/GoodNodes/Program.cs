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
    int expected = nodes.Count(node => paths[node].All(p => p.val <= node.val));
    if (solution.GoodNodes(root) != expected) throw new Exception();
}

var chain = new TreeNode(-10000);
for (int i = 1; i < 100000; i++) chain = new TreeNode(-10000, chain);
if (solution.GoodNodes(chain) != 100000) throw new Exception();
Console.WriteLine("Count Good Nodes in Binary Tree passed.");
