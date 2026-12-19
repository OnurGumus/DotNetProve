static IEnumerable<TreeNode?> Trees(int first, int count)
{
    if (count == 0) yield return null;
    for (int i = 0; i < count; i++)
        foreach (var left in Trees(first, i))
            foreach (var right in Trees(first + i + 1, count - i - 1))
                yield return new TreeNode((first + i) * 2, left, right);
}

var solution = new Solution();
int cases = 0;
void Check(TreeNode? original, int key)
{
    var before = new HashSet<TreeNode>();
    var expected = new SortedSet<int>();
    TreeNode? Copy(TreeNode? p)
    {
        if (p == null) return null;
        if (!expected.Add(p.val)) throw new Exception("Invalid test input");
        var copy = new TreeNode(p.val, Copy(p.left), Copy(p.right));
        before.Add(copy);
        return copy;
    }

    var root = Copy(original);
    expected.Remove(key);
    var result = solution.DeleteNode(root, key);
    var keys = new List<int>();
    void Visit(TreeNode? p)
    {
        if (p == null) return;
        if (!before.Remove(p)) throw new Exception("Repeated or new node");
        Visit(p.left);
        keys.Add(p.val);
        Visit(p.right);
    }
    Visit(result);
    if (!keys.SequenceEqual(expected)) throw new Exception($"Wrong in-order result for {key}");
    cases++;
}

for (int size = 0; size <= 9; size++)
    foreach (var root in Trees(0, size))
        for (int key = -1; key < 2 * size; key++)
            Check(root, key);

var extremes = new TreeNode(0, new TreeNode(int.MinValue), new TreeNode(int.MaxValue));
foreach (int key in new[] { int.MinValue, -1, 0, 1, int.MaxValue }) Check(extremes, key);
TreeNode? chain = null;
for (int i = 1; i <= 2000; i++) chain = new TreeNode(i, chain);
Check(new TreeNode(0, new TreeNode(-1), chain), 0);
Check(chain, 1);
Check(chain, 0);
Console.WriteLine($"Checked {cases} deletions for exact in-order keys and node reuse.");
