var random = new Random(2130);
foreach (int n in Enumerable.Range(1, 100).Select(i => 2*i).Append(100000))
{
    int[] a = Enumerable.Range(0, n).Select(_ => random.Next(1, 100001)).ToArray();
    ListNode? head = null;
    foreach (int x in a) head = new ListNode(x, head);
    if (new Solution().PairSum(head!) != a.Zip(a.Reverse(), (x,y) => x+y).Max())
        throw new Exception($"Twin sums for {n}");
}
Console.WriteLine("Maximum Twin Sum of a Linked List passed.");
