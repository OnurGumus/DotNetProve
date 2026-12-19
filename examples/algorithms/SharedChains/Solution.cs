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
    public ListNode? GetIntersectionNode(ListNode? a, ListNode? b)
    {
        var p = a;
        var q = b;

        while (p != q)
        {
            p = p == null ? b : p.next;
            q = q == null ? a : q.next;
        }

        return p;
    }
}
