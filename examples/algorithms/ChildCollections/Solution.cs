public class ArrayNode
{
    public ArrayNode?[] Children = [];
}

public class ListNode
{
    public List<ListNode?> Children = [];
}

public class Solution
{
    public ArrayNode? Mirror(ArrayNode? root)
    {
        if (root == null) return null;
        Array.Reverse(root.Children);
        foreach (var child in root.Children)
            Mirror(child);
        return root;
    }

    public ListNode? Mirror(ListNode? root)
    {
        if (root == null) return null;
        foreach (var child in root.Children)
            Mirror(child);
        root.Children.Reverse();
        return root;
    }
}
