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
    var levels = new List<List<int>>();
    void Visit(TreeNode? node, int depth)
    {
        if (node == null) return;
        if (levels.Count == depth) levels.Add(new List<int>());
        levels[depth].Add(node.val);
        Visit(node.left, depth + 1);
        Visit(node.right, depth + 1);
    }
    Visit(root, 0);
    if (!solution.RightSideView(root).SequenceEqual(levels.Select(level => level.Last())))
        throw new Exception();
}
if (solution.RightSideView(null).Count != 0) throw new Exception();
// The right subtree ends before the deepest visible level.
var sparse = new TreeNode(1, new TreeNode(2, null, new TreeNode(4)), new TreeNode(3));
if (!solution.RightSideView(sparse).SequenceEqual(new[] { 1, 3, 4 }))
    throw new Exception("Missed the last node at a sparse level");
Console.WriteLine("Binary Tree Right Side View passed.");
