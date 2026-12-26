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

/// <summary>LeetCode 328. Separate positions by alternating links, then join the two chains.</summary>
public class Solution
{
    /// <summary>Save the even head. Each pair of rewrites grows both lists in original order.</summary>
    public ListNode? OddEvenList(ListNode? head)
    {
        if (head == null) return null;
        var odd = head;
        var even = head.next;
        var firstEven = even;
        while (even?.next != null)
        {
            odd.next = even.next;
            odd = odd.next!;
            even.next = odd.next;
            even = even.next;
        }
        odd.next = firstEven;
        return head;
    }
}
