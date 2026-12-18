public class ListNode
{
    public int val;
    public ListNode? next;

    public ListNode(int val = 0, ListNode? next = null)
    {
        this.val = val;
        this.next = next;
    }
}

public class Solution
{
    public ListNode? MergeTwoLists(ListNode? a, ListNode? b)
    {
        if (a == null) return b;
        if (b == null) return a;

        if (a.val <= b.val)
        {
            a.next = MergeTwoLists(a.next, b);
            return a;
        }

        b.next = MergeTwoLists(a, b.next);
        return b;
    }
}
