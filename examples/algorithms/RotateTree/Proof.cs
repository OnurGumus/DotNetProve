#if PROOF
static class Proof
{
    [Prove, NoThrow]
    static bool EveryQuadrant(Quad? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(Quad.NW), nameof(Quad.NE), nameof(Quad.SE), nameof(Quad.SW)));
        var before = Prove.TreeNodes(root);
        var result = new Solution().RotateClockwise(root);
        return Prove.PermutedChildren(result, before,
            nameof(Quad.SW), nameof(Quad.NW), nameof(Quad.NE), nameof(Quad.SE));
    }
}
#endif
