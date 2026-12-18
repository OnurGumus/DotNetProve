#if PROOF
static class Proof
{
    [Prove, NoThrow, NoOverflow]
    static bool MovePreservesForest(Node? source, int from, Node? destination, int to)
    {
        Prove.Assume(Prove.IsForest(source, destination, nameof(Node.Children)));
        var before = Prove.ForestNodes(source, destination);
        TreeEditor.Move(source, from, destination, to);
        return Prove.ChildMoved(source, from, destination, to, before);
    }
}
#endif
