#if PROOF
static class Proof
{
    [Prove, NoThrow]
    static bool Insertion(Node? root, int index, Node? child)
    {
        Prove.Assume(Prove.IsTree(root, nameof(Node.Children)));
        Prove.Assume(Prove.IsTree(child, nameof(Node.Children)));
        Prove.Assume(Prove.DisjointTrees(root, child));
        var before = Prove.TreeNodes(root);
        TreeEditor.Insert(root, index, child);
        return Prove.ChildInserted(root, before, index, child);
    }

    [Prove, NoThrow]
    static bool Removal(Node? root, int index)
    {
        Prove.Assume(Prove.IsTree(root, nameof(Node.Children)));
        var before = Prove.TreeNodes(root);
        TreeEditor.Remove(root, index);
        return Prove.ChildRemoved(root, before, index);
    }

    [Prove, NoThrow]
    static bool Replacement(Node? root, int index, Node? child)
    {
        Prove.Assume(Prove.IsTree(root, nameof(Node.Children)));
        Prove.Assume(Prove.IsTree(child, nameof(Node.Children)));
        Prove.Assume(Prove.DisjointTrees(root, child));
        var before = Prove.TreeNodes(root);
        TreeEditor.Replace(root, index, child);
        return Prove.ChildReplaced(root, before, index, child);
    }

    [Prove, NoThrow]
    static bool RecursiveRemoval(Node? root, int index)
    {
        Prove.Assume(Prove.IsTree(root, nameof(Node.Children)));
        var before = Prove.TreeNodes(root);
        TreeEditor.Prune(root, index);
        return Prove.ChildRemovedAtEveryNode(root, before, index);
    }
}
#endif
