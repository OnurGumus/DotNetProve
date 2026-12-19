public class Node
{
    public List<Node?> Children = [];
}

public static class TreeEditor
{
    public static void Insert(Node? parent, int index, Node? child)
    {
        if (parent == null || index < 0 || index > parent.Children.Count) return;
        parent.Children.Insert(index, child);
    }

    public static void Remove(Node? parent, int index)
    {
        if (parent == null || index < 0 || index >= parent.Children.Count) return;
        parent.Children.RemoveAt(index);
    }

    public static void Replace(Node? parent, int index, Node? child)
    {
        if (parent == null || index < 0 || index >= parent.Children.Count) return;
        parent.Children[index] = child;
    }

    public static void Prune(Node? root, int index)
    {
        if (root == null) return;
        if (index >= 0 && index < root.Children.Count)
            root.Children.RemoveAt(index);
        foreach (var child in root.Children)
            Prune(child, index);
    }
}
