var solution = new Solution();
int count = 0;
void Check(int[] keys)
{
    var remaining = new Dictionary<ListNode, int>(ReferenceEqualityComparer.Instance);
    ListNode? head = null;
    foreach (var k in keys.Reverse())
    {
        head = new ListNode(k, head);
        remaining.Add(head, k);
    }
    var expected = keys.Order().ToArray();
    var result = solution.SortList(head);
    int index = 0;
    for (var p = result; p != null; p = p.next)
    {
        if (!remaining.Remove(p, out int original)) throw new Exception("New or repeated node");
        if (p.val != original || p.val != expected[index++]) throw new Exception("Value or order changed");
    }
    if (remaining.Count != 0) throw new Exception("Lost node");
    count++;
}

void Generate(int[] keys, int i)
{
    if (i == keys.Length) { Check(keys); return; }
    for (int k = -1; k <= 1; k++)
    {
        keys[i] = k;
        Generate(keys, i + 1);
    }
}

for (int n = 0; n <= 9; n++) Generate(new int[n], 0);
Check([4, 2, 1, 3]);
Check([-1, 5, 3, 4, 0]);
Check([int.MaxValue, 0, int.MinValue, int.MaxValue, int.MinValue]);
var random = new Random(17);
Check(Enumerable.Range(0, 50000).Select(_ => random.Next(-100000, 100001)).ToArray());
Check(Enumerable.Range(0, 50000).Reverse().ToArray());
Check(new int[50000]);
Console.WriteLine($"Checked {count} lists for sortedness, exact node reuse, unchanged keys and null termination.");
