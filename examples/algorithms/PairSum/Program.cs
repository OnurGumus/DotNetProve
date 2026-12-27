var random = new Random(2130);
foreach (int n in Enumerable.Range(1, 100).Select(i => 2*i).Append(100000))
{
    int[] a = Enumerable.Range(0, n).Select(_ => random.Next(1, 100001)).ToArray();
    ListNode? head = null;
    foreach (int x in a) head = new ListNode(x, head);
    if (new Solution().PairSum(head!) != a.Zip(a.Reverse(), (x,y) => x+y).Max())
        throw new Exception($"Twin sums for {n}");
}
var ends = new ListNode(100000, new ListNode(1, new ListNode(2, new ListNode(100000))));
if (new Solution().PairSum(ends) != 200000 || ends.next!.next!.val != 2)
    throw new Exception("outer twins or changed chain");
Console.WriteLine("Maximum Twin Sum of a Linked List passed.");
