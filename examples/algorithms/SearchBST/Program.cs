var random = new Random(700);
var solver = new Solution();
var nodes = Enumerable.Range(1, 5000).Select(i => new TreeNode(2 * i)).ToArray();
TreeNode? Build(int lo, int hi)
{
    if (lo == hi) return null;
    int i = random.Next(lo, hi);
    nodes[i].left = Build(lo, i);
    nodes[i].right = Build(i + 1, hi);
    return nodes[i];
}
var root = Build(0, nodes.Length);
for (int key = 1; key <= 10001; key++)
    if (solver.SearchBST(root!, key) != (key % 2 == 0 ? nodes[key / 2 - 1] : null))
        throw new Exception($"Wrong subtree for {key}");
Console.WriteLine("Search in a Binary Search Tree passed.");
