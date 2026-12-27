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
    foreach (int target in new[] { -5, 0, 3 })
    {
        int expected = 0;
        foreach (var path in paths.Values)
        {
            long sum = 0;
            foreach (var node in path.Reverse())
                if ((sum += node.val) == target) expected++;
        }
        if (solution.PathSum(root, target) != expected) throw new Exception();
    }
}

TreeNode? chain = null;
for (int i = 0; i < 1000; i++) chain = new TreeNode(1000000000, chain);
if (solution.PathSum(chain, 0) != 0 || solution.PathSum(null, 0) != 0) throw new Exception();
// A sibling must not inherit the left child's zero prefix.
if (solution.PathSum(new TreeNode(0, new TreeNode(0), new TreeNode(0)), 0) != 5)
    throw new Exception("Prefix escaped into the sibling");
TreeNode? zeros = null;
for (int i = 0; i < 1000; i++) zeros = new TreeNode(0, null, zeros);
if (solution.PathSum(zeros, 0) != 500500) throw new Exception("Repeated zero prefixes");
if (solution.PathSum(new TreeNode(int.MinValue, new TreeNode(int.MinValue)), 0) != 0)
    throw new Exception("Narrow prefix");
Console.WriteLine("Path Sum III passed.");
