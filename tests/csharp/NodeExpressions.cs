#nullable enable
using System.Collections.Generic;
using System.Linq;

public static class NodeExpressionChecks
{
    [Prove, NoThrow]
    static bool ProjectBeforeCall(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var expected = Prove.Nodes(head).Reverse();
        return Prove.SameNodes(NodeOperations.Swap(head), expected);
    }

    [ProveFails("chain of length 2: wrong result head")]
    static bool EarlyProjectionStillChecksLinks(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var expected = Prove.Nodes(head).Reverse();
        return Prove.SameNodes(NodeOperations.LoseRest(head), expected);
    }

    [Prove, NoThrow]
    static bool ComposeAcrossCall(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var backwards = Prove.Nodes(head).Reverse();
        var result = NodeOperations.Tail(head);
        var forwards = backwards.Reverse();
        return Prove.SameNodes(result, forwards.Skip(1));
    }

    [Prove, NoThrow]
    static bool ComposeTwoSkips(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var rest = Prove.Nodes(head).Skip(1);
        var expected = rest.Skip(1);
        return Prove.SameNodes(DropTwo(head), expected);
    }

    static CellNode? DropTwo(CellNode? head) => head?.Rest?.Rest;

    [Prove, NoThrow]
    static bool SnapshotLocalsForMerge(OrderedNode? a, OrderedNode? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Acyclic(b, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Disjoint(a, b));
        Prove.Assume(Prove.Sorted(a, nameof(OrderedNode.val)));
        Prove.Assume(Prove.Sorted(b, nameof(OrderedNode.val)));
        var right = Prove.Nodes(b);
        var left = Prove.Nodes(a);
        var result = new OrderedLinks().MergeTwoLists(a, b);
        return Prove.Sorted(result, nameof(OrderedNode.val))
            && Prove.SameNodeSet(result, left.Concat(right));
    }

    [Prove, NoThrow]
    static bool SharedQueryWithLocals(LinkItem? a, LinkItem? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(LinkItem.After)));
        Prove.Assume(Prove.Acyclic(b, nameof(LinkItem.After)));
        var left = Prove.Nodes(a);
        var right = Prove.Nodes(b);
        var comparer = ReferenceEqualityComparer.Instance;
        var common = left.Intersect<LinkItem>(right, comparer);
        var result = new PairQueries().Meet(a, b);
        return common.FirstOrDefault() == result;
    }

    [ProveFails("skipped: take node snapshots before")]
    static bool SnapshotAfterMutation(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var result = NodeOperations.Swap(head);
        return Prove.SameNodes(result, Prove.Nodes(head).Reverse());
    }

    [ProveFails("skipped: expected a node snapshot")]
    static bool ComparesOldHead(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var expected = Prove.Nodes(head).Reverse();
        NodeOperations.Swap(head);
        return Prove.SameNodes(head, expected);
    }

    [ProveFails("skipped: expected a node snapshot")]
    static bool ExtraTransformation(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var expected = Prove.Nodes(head).Reverse();
        var result = NodeOperations.Swap(head);
        return Prove.SameNodes(NodeOperations.Swap(result), expected);
    }

    [ProveFails("chain of length 1: wrong successor or non-null tail")]
    static bool SkipAfterReverse(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var expected = Prove.Nodes(head).Reverse().Skip(1);
        return Prove.SameNodes(NodeOperations.Swap(head), expected);
    }

    [ProveFails("skipped: expected a node snapshot")]
    static bool UneditedKeySnapshot(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key));
        var other = Prove.TreeKeys(root, nameof(BranchNode.Key));
        other.Remove(key);
        var result = new TreeKeyChanges().DeleteNode(root, key);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && expected.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }
}
