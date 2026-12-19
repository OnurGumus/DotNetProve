var solution = new Solution();
int cases = 0;
void Check(int size, int entry)
{
    var nodes = Enumerable.Range(0, size).Select(_ => new ListNode(7)).ToArray();
    for (int i = 1; i < size; ++i) nodes[i - 1].next = nodes[i];
    if (entry >= 0) nodes[^1].next = nodes[entry];
    var head = nodes.FirstOrDefault();
    var before = nodes.Select(n => n.next).ToArray();
    var seen = new HashSet<ListNode>(ReferenceEqualityComparer.Instance);
    var p = head;
    while (p != null && seen.Add(p)) p = p.next;
    if (solution.HasCycle(head) != (p != null))
        throw new Exception($"Wrong answer on {size} nodes, entry {entry}");
    for (int i = 0; i < size; ++i)
        if (before[i] != nodes[i].next || nodes[i].val != 7)
            throw new Exception("Changed a node");
    cases++;
}
for (int n = 0; n <= 128; ++n)
    for (int i = -1; i < n; ++i) Check(n, i);
foreach (int entry in new[] { -1, 0, 1, 50000, 99999 }) Check(100000, entry);
Console.WriteLine($"Checked {cases} shapes against a reference-identity set and verified input preservation.");
