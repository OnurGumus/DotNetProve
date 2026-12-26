var solution = new Solution();
foreach (int n in Enumerable.Range(1, 200).Append(99999).Append(100000))
{
    var nodes = Enumerable.Range(0, n).Select(i => new ListNode(i % 3)).ToArray();
    for (int i = 1; i < n; i++) nodes[i - 1].next = nodes[i];
    var result = solution.OddEvenList(nodes[0]);
    foreach (int i in Enumerable.Range(0, n).OrderBy(i => i % 2))
    {
        if (result != nodes[i] || result.val != i % 3) throw new Exception($"Wrong node {i} of {n}");
        result = result.next;
    }
    if (result != null) throw new Exception("Unexpected suffix or cycle");
}

if (solution.OddEvenList(null) != null) throw new Exception();
Console.WriteLine("Odd Even Linked List passed.");
