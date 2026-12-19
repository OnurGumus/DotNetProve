var random = new Random(206);
int count = 0;
foreach (int n in Enumerable.Range(0, 257).Concat(new[] { 5000, 100000 }))
{
    int[] values = Enumerable.Range(0, n).Select(i => (i % 6) switch
    {
        0 => int.MinValue,
        1 => int.MaxValue,
        _ => random.Next(-2, 3)
    }).ToArray();
    var nodes = values.Select(v => new ListNode(v)).ToArray();
    for (int i = 1; i < n; ++i) nodes[i - 1].next = nodes[i];
    ListNode? p = nodes.FirstOrDefault();
    for (int round = 0; round < 2; ++round)
    {
        p = new Solution().ReverseList(p);
        var current = p;
        for (int i = 0; i < n; ++i)
        {
            int j = round == 0 ? n - i - 1 : i;
            if (current != nodes[j] || current.val != values[j])
                throw new Exception($"Lost or changed node {j} in list of length {n}");
            current = current.next;
        }
        if (current != null) throw new Exception("Unexpected suffix or cycle");
        ++count;
    }
}
Console.WriteLine($"Checked identity, order, payloads and null termination on {count} reversals.");
