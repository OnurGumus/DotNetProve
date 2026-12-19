static IEnumerable<TreeNode?> Shapes(int size)
{
    if (size == 0) yield return null;
    for (int i = 0; i < size; i++)
        foreach (var left in Shapes(i))
            foreach (var right in Shapes(size - 1 - i))
                yield return new TreeNode(size % 2, left, right);
}

static void Save(TreeNode? p, Dictionary<TreeNode, (int val, TreeNode? left, TreeNode? right)> nodes)
{
    if (p == null) return;
    nodes.Add(p, (p.val, p.left, p.right));
    Save(p.left, nodes);
    Save(p.right, nodes);
}

int count = 0;
var solution = new Solution();
for (int size = 0; size <= 9; size++)
    foreach (var root in Shapes(size))
    {
        var before = new Dictionary<TreeNode, (int val, TreeNode? left, TreeNode? right)>();
        Save(root, before);
        if (solution.InvertTree(root) != root) throw new Exception("Changed root");
        foreach (var (node, old) in before)
            if (node.val != old.val || node.left != old.right || node.right != old.left)
                throw new Exception("Wrong identity or link");
        solution.InvertTree(root);
        foreach (var (node, old) in before)
            if (node.val != old.val || node.left != old.left || node.right != old.right)
                throw new Exception("Failed to restore");
        count++;
    }
Console.WriteLine($"Checked all {count} binary tree shapes through nine nodes.");
