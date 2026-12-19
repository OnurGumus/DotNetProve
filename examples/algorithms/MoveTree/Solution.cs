public class Node
{
    public List<Node?> Children = [];
}

public static class TreeEditor
{
    public static void Move(Node? source, int from, Node? destination, int to)
    {
        if (source == null || destination == null) return;
        if ((uint)from >= (uint)source.Children.Count) return;
        int limit = destination.Children.Count;
        if (source == destination) limit--;
        if ((uint)to > (uint)limit) return;

        var child = source.Children[from];
        if (Contains(child, destination)) return;
        source.Children.RemoveAt(from);
        destination.Children.Insert(to, child);
    }

    static bool Contains(Node? root, Node target)
    {
        if (root == null) return false;
        if (root == target) return true;
        for (int i = 0; i < root.Children.Count; i++)
            if (Contains(root.Children[i], target)) return true;
        return false;
    }
}
