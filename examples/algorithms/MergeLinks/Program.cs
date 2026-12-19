var solution = new Solution();
int count = 0;
void Check(int[] a, int[] b)
{
    var remaining = new Dictionary<ListNode, int>(ReferenceEqualityComparer.Instance);
    ListNode? Chain(int[] keys)
    {
        ListNode? p = null;
        for (int i = keys.Length - 1; i >= 0; i--)
        {
            p = new ListNode(keys[i], p);
            remaining.Add(p, keys[i]);
        }
        return p;
    }

    var result = solution.MergeTwoLists(Chain(a), Chain(b));
    int previous = int.MinValue;
    for (var p = result; p != null; p = p.next)
    {
        if (!remaining.Remove(p, out int key)) throw new Exception("New or repeated node");
        if (p.val != key || key < previous) throw new Exception("Changed key or wrong order");
        previous = key;
    }
    if (remaining.Count != 0) throw new Exception("Lost node");
    count++;
}

IEnumerable<int[]> Inputs(int[] prefix, int min)
{
    yield return prefix;
    if (prefix.Length == 6) yield break;
    for (int i = min; i <= 1; i++)
        foreach (var result in Inputs([.. prefix, i], i))
            yield return result;
}

var inputs = Inputs([], -1).ToArray();
foreach (var a in inputs)
foreach (var b in inputs)
    Check(a, b);
Check([1, 2, 4], [1, 3, 4]);
Check([int.MinValue, -1, int.MaxValue], [int.MinValue, 0, int.MaxValue]);
Check(Enumerable.Range(0, 50000).Select(i => 2 * i).ToArray(),
      Enumerable.Range(0, 50000).Select(i => 2 * i + 1).ToArray());
Console.WriteLine($"Checked {count} disjoint pairs for order, identity, unchanged values and null termination.");

// Outside the contract, a shared singleton becomes a self-loop.
var shared = new ListNode(5);
var cyclic = solution.MergeTwoLists(shared, shared);
if (cyclic != shared || cyclic.next != shared) throw new Exception("Expected a self-loop");
Console.WriteLine("Reproduced the shared-singleton self-loop.");
