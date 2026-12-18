static IEnumerable<TreeNode?> Trees(int size)
{
    if (size == 0) yield return null;
    for (int i = 0; i < size; i++)
        foreach (var left in Trees(i))
            foreach (var right in Trees(size - 1 - i))
                for (int value = -1; value <= 1; value++)
                    yield return new TreeNode(value, left, right);
}

int count = 0, accepted = 0;
var solution = new Solution();
void Check(TreeNode? root)
{
    var before = new List<(TreeNode node, int key, TreeNode? left, TreeNode? right)>();
    void Visit(TreeNode? p)
    {
        if (p == null) return;
        Visit(p.left);
        before.Add((p, p.val, p.left, p.right));
        Visit(p.right);
    }
    Visit(root);
    bool expected = true;
    for (int i = 1; i < before.Count; i++)
        if (before[i - 1].key >= before[i].key) expected = false;
    if (solution.IsValidBST(root) != expected) throw new Exception("Unexpected verdict");
    foreach (var (node, key, left, right) in before)
        if (node.val != key || node.left != left || node.right != right)
            throw new Exception("Tree was modified");
    if (expected) accepted++;
    count++;
}

for (int n = 0; n <= 6; n++)
    foreach (var t in Trees(n)) Check(t);
Check(new TreeNode(int.MinValue));
Check(new TreeNode(int.MaxValue));
Check(new TreeNode(0, new TreeNode(int.MinValue), new TreeNode(int.MaxValue)));
Check(new TreeNode(5, new TreeNode(1), new TreeNode(4, new TreeNode(3), new TreeNode(6))));
Check(new TreeNode(10, new TreeNode(5, null, new TreeNode(12))));
TreeNode? chain = null;
for (int i = 2000; i >= 1; i--) chain = new TreeNode(i, null, chain);
Check(chain);
Check(new TreeNode(1000, chain));
Console.WriteLine($"Checked {count} trees by in-order traversal and verified every original field. Accepted {accepted}.");
