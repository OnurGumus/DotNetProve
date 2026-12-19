static ListNode? Prepend(int count, ListNode? tail)
{
    while (count-- > 0) tail = new ListNode(42, tail);
    return tail;
}

static IEnumerable<ListNode> Nodes(ListNode? head)
{
    for (var p = head; p != null; p = p.next) yield return p;
}

int cases = 0;
void Check(int left, int right, int shared)
{
    var tail = Prepend(shared, null);
    var a = Prepend(left, tail);
    var b = Prepend(right, tail);
    var before = Nodes(a).Concat(Nodes(b)).Select(n => (n, n.next, n.val)).ToArray();
    var actual = new Solution().GetIntersectionNode(a, b);
    if (!ReferenceEquals(actual, tail) || before.Any(x => x.n.next != x.next || x.n.val != x.val))
        throw new Exception($"Wrong identity or mutation for {left}, {right}, {shared}");
    cases++;
}

for (int left = 0; left <= 20; left++)
    for (int right = 0; right <= 20; right++)
        for (int shared = 0; shared <= 20; shared++)
            Check(left, right, shared);
Check(100000, 1, 99999);
Check(0, 100000, 0);
Check(99999, 100000, 0);
Console.WriteLine($"Checked identity and input preservation for {cases} pairs, all payloads equal.");
