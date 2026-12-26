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

/// <summary>LeetCode 2095. Find the predecessor so deletion takes a single link change.</summary>
public class Solution
{
    /// <summary>Starting fast two links ahead stops the slow cursor just before
    /// index floor(n/2). For even lengths this removes the later middle.</summary>
    public ListNode? DeleteMiddle(ListNode? head)
    {
        if (head?.next == null) return null;
        var slow = head;
        var fast = head.next.next;
        while (fast?.next != null)
        {
            slow = slow.next!;
            fast = fast.next.next;
        }
        slow.next = slow.next!.next;
        return head;
    }
}
