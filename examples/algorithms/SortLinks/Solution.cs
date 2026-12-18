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
    public ListNode? SortList(ListNode? head)
    {
        if (head == null || head.next == null) return head;

        var slow = head;
        var fast = head.next;
        while (fast != null && fast.next != null)
        {
            slow = slow.next!;
            fast = fast.next.next;
        }

        var mid = slow.next;
        slow.next = null;
        var left = SortList(head);
        var right = SortList(mid);
        return Merge(left, right);
    }

    private ListNode? Merge(ListNode? list1, ListNode? list2)
    {
        var dummy = new ListNode();
        var tail = dummy;
        while (list1 != null && list2 != null)
        {
            if (list1.val <= list2.val)
            {
                tail.next = list1;
                list1 = list1.next;
            }
            else
            {
                tail.next = list2;
                list2 = list2.next;
            }
            tail = tail.next;
        }
        tail.next = list1 ?? list2;
        return dummy.next;
    }
}
