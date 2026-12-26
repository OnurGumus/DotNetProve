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
    /// <summary>Reverses an acyclic chain in place, using constant extra space.</summary>
    /// <returns>The original tail, or null for an empty chain.</returns>
    /// <remarks>At each step, prev heads the reversed prefix and head starts
    /// the untouched suffix. Moving one node preserves every object.</remarks>
    public ListNode? ReverseList(ListNode? head)
    {
        ListNode? prev = null;
        while (head != null)
        {
            // Save the only path to the suffix before reversing this link.
            var next = head.next;
            head.next = prev;
            prev = head;
            head = next;
        }
        return prev;
    }
}
