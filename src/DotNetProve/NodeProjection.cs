sealed partial class Proof
{
    // Two acyclic chains partition into three disjoint ordered runs.
    // A common node has exactly one successor, hence all following
    // nodes are common in the same order. Any run may be empty.
    enum RunId { Left, Right, Shared }
    sealed record NodeProjection(RunId[] Runs, bool Last) : NodeValue;
    sealed record Runs(RunId[] Items) : NodeValue;
    abstract record ChainOrder : NodeValue;
    sealed record ChainImage(int Input, int Skip = 0, bool Reverse = false) : ChainOrder;
    sealed record ChainJoin(ChainOrder Left, ChainOrder Right) : ChainOrder;
    // Counted from the original snapshot, even when applied to a shorter projection.
    sealed record ChainFraction(ChainOrder Source, int Divisor, bool Keep) : ChainOrder;
    sealed record ChainSlice(ChainOrder Source, int Count, bool Keep, bool End) : ChainOrder;
    sealed record ChainReverse(ChainOrder Source) : ChainOrder;
    // Count on a proof snapshot denotes its mathematical length. Keep
    // the counted sequence separate from the one being indexed.
    sealed record ChainIndex(ChainOrder Counted, int Subtract = 0, int Divisor = 1) : NodeValue;
    sealed record ChainLookup(ChainOrder Source, NodeValue Index) : NodeValue;
    sealed record CombinedChains : NodeValue;
    sealed record IdentityComparer : NodeValue;

    static Unsupported BadProjection() =>
        new("expected a LINQ query over Nodes with reference equality and FirstOrDefault or LastOrDefault");

    // Projections consume frozen snapshots, never the current contents of
    // the heap. Their meaning is independent of the local or stack slot.
    NodeValue ProjectNodes(string key, NodeValue[] args, NodeDomain domain, int pc)
    {
        const string unary = "(" + LinqSource + ")" + LinqSource + "`1";
        const string count = "(" + LinqSource + ",Int32)" + LinqSource + "`1";
        const string sets = "(" + LinqSource + "," + LinqSource +
            ",System.Collections.Generic.IEqualityComparer`1<!!0>)" + LinqSource + "`1";
        const string select = "(" + LinqSource + ")!!0`1";
        switch (key, args)
        {
            case (Linq + "Count(" + LinqSource + ")Int32`1", [ChainOrder source]) when domain == NodeDomain.Chain:
                return new ChainIndex(source);
            case (Linq + "ElementAtOrDefault(" + LinqSource + ",Int32)!!0`1",
                [ChainOrder source, NodeNumber or ChainIndex]) when domain == NodeDomain.Chain:
                return new ChainLookup(source, args[1]);
            case (Linq + "FirstOrDefault" + select, [ChainOrder source]) when domain == NodeDomain.Chain:
                return new ChainLookup(source, new NodeNumber(0));
            case (Linq + "LastOrDefault" + select, [ChainOrder source]) when domain == NodeDomain.Chain:
                return new ChainLookup(source, new ChainIndex(source, 1));
            case (Linq + "Reverse" + unary, [ChainImage image]):
                return image with { Reverse = !image.Reverse };
            case (Linq + "Reverse" + unary, [ChainOrder source]):
                return new ChainReverse(source);
            case (Linq + "Skip" + count or Linq + "Take" + count,
                [ChainOrder source, ChainIndex(ChainImage(0, 0, false), 0, var divisor)]) when domain == NodeDomain.Chain:
                return new ChainFraction(source, divisor, key == Linq + "Take" + count);
            case (Linq + "Skip" + count,
                [ChainImage { Reverse: false } image, NodeNumber { Value: >= 0 } n])
                when n.Value <= int.MaxValue - image.Skip:
                return image with { Skip = image.Skip + n.Value };
            case (_, [ChainOrder source, NodeNumber { Value: >= 0 } n]) when domain == NodeDomain.Chain:
                return key switch
                {
                    Linq + "Skip" + count => new ChainSlice(source, n.Value, false, false),
                    Linq + "Take" + count => new ChainSlice(source, n.Value, true, false),
                    Linq + "SkipLast" + count => new ChainSlice(source, n.Value, false, true),
                    Linq + "TakeLast" + count => new ChainSlice(source, n.Value, true, true),
                    _ => throw new Unsupported($"unsupported node snapshot projection {Short(key)} at {Where(_self, pc)}")
                };
            case (Linq + "Concat(" + LinqSource + "," + LinqSource + ")" + LinqSource + "`1", _):
                if (domain == NodeDomain.Chain && args is [ChainOrder lhs, ChainOrder rhs])
                    return new ChainJoin(lhs, rhs);
                if (args is not [ChainImage(0, 0, false), ChainImage(1, 0, false)])
                    throw new Unsupported("snapshot both input chains in order");
                return new CombinedChains();
            case (Linq + "FirstOrDefault" + select, [Runs first]):
                return new NodeProjection(first.Items, false);
            case (Linq + "LastOrDefault" + select, [Runs last]):
                return new NodeProjection(last.Items, true);
            case (_, [Runs left, Runs right, IdentityComparer]):
                return new Runs(key switch
                {
                    Linq + "Intersect" + sets => left.Items.Intersect(right.Items).ToArray(),
                    Linq + "Except" + sets => left.Items.Except(right.Items).ToArray(),
                    Linq + "Union" + sets => left.Items.Union(right.Items).ToArray(),
                    _ => throw BadProjection()
                });
            default:
                if (args.Any(a => a is Runs)) throw BadProjection();
                throw new Unsupported($"unsupported node snapshot projection {Short(key)} at {Where(_self, pc)}");
        }
    }
}
