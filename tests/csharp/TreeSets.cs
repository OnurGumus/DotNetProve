#nullable enable

public class TreeKeyChanges
{
    public BranchNode? DeleteNode(BranchNode? root, int key)
    {
        if (root == null) return null;

        if (key < root.Key)
            root.A = DeleteNode(root.A, key);
        else if (key > root.Key)
            root.B = DeleteNode(root.B, key);
        else
        {
            if (root.A == null) return root.B;
            if (root.B == null) return root.A;

            var successor = root.B;
            while (successor.A != null)
                successor = successor.A;

            root.Key = successor.Key;
            root.B = DeleteNode(root.B, successor.Key);
        }

        return root;
    }

    [Prove, NoThrow]
    static bool PreservesOtherKeys(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key));
        expected.Remove(key);
        var result = new TreeKeyChanges().DeleteNode(root, key);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && expected.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }

    // Walk right from the left subtree. Update the child before
    // overwriting the key and keep the replacement in a local.
    static BranchNode? Previous(BranchNode? p, int x)
    {
        if (p == null) return p;
        if (p.Key < x)
        {
            p.B = Previous(p.B, x);
            return p;
        }
        if (x < p.Key)
        {
            p.A = Previous(p.A, x);
            return p;
        }
        if (p.B == null) return p.A;
        if (p.A == null) return p.B;
        var q = p.A;
        while (q.B != null) q = q.B;
        int replacement = q.Key;
        p.A = Previous(p.A, replacement);
        p.Key = replacement;
        return p;
    }

    static BranchNode? Duplicate(BranchNode? p, int x)
    {
        if (p == null) return null;
        if (x < p.Key) p.A = Duplicate(p.A, x);
        else if (x > p.Key) p.B = Duplicate(p.B, x);
        else
        {
            if (p.A == null) return p.B;
            if (p.B == null) return p.A;
            var q = p.B;
            while (q.A != null) q = q.A;
            p.Key = q.Key;
            p.B = Duplicate(p.B, x);
        }
        return p;
    }

    static BranchNode? Drop(BranchNode? p, int x)
    {
        if (p == null) return null;
        if (x < p.Key) p.A = Drop(p.A, x);
        else if (x > p.Key) p.B = Drop(p.B, x);
        else return p.A;
        return p;
    }

    static BranchNode? Missing(BranchNode? p, int x)
    {
        if (p == null) return p;
        if (p.A == null && p.B == null) return null;
        return p;
    }

    static BranchNode? Cycle(BranchNode? p, int x)
    {
        if (p != null) p.A = p;
        return p;
    }

    static BranchNode? Repeat(BranchNode? p, int x) =>
        p == null ? null : Repeat(p, x);

    static BranchNode? DifferentLinks(BranchNode? p, int x)
    {
        if (p == null) return null;
        var q = p;
        while (q.A != null) q = q.B!;
        return q;
    }

    // A repeated call with a different key can terminate, but its
    // argument is not a strict subtree. Never trust a circular summary.
    static BranchNode? Retry(BranchNode? p, int x)
    {
        if (p == null) return null;
        // Here both x and zero are smaller than every key.
        if (p.A == null && p.Key > 0 && x < 0) return Retry(p, 0);
        if (x < p.Key) p.A = Retry(p.A, x);
        else if (x > p.Key) p.B = Retry(p.B, x);
        else
        {
            if (p.A == null) return p.B;
            if (p.B == null) return p.A;
            var q = p.B;
            while (q.A != null) q = q.A;
            p.Key = q.Key;
            p.B = Retry(p.B, p.Key);
        }
        return p;
    }

    [Prove, NoThrow]
    static bool UsesPredecessor(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key));
        expected.Remove(key);
        var result = Previous(root, key);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && expected.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }

    [ProveFails("expected [-1,1], returned [-1,1,1]")]
    static bool LeavesDuplicate(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key));
        expected.Remove(key);
        var result = Duplicate(root, key);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && expected.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }

    [ProveFails("expected [0], returned []")]
    static bool DropsSubtree(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key));
        expected.Remove(key);
        var result = Drop(root, key);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && expected.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }

    [ProveFails("expected [0], returned []")]
    static bool DeletesAbsentKey(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key));
        expected.Remove(key);
        var result = Missing(root, key);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && expected.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }

    [ProveFails("shared or cyclic result")]
    static bool CreatesCycle(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key));
        expected.Remove(key);
        var result = Cycle(root, key);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && expected.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }

    [ProveFails("repeats a recursive call")]
    static bool NeverDescends(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key));
        expected.Remove(key);
        var result = Repeat(root, key);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && expected.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }

    [ProveFails("skipped: expected a cursor")]
    static bool MalformedWalk(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key));
        expected.Remove(key);
        var result = DifferentLinks(root, key);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && expected.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }

    [ProveFails("skipped: expected a node snapshot")]
    static bool WrongTreeSnapshot(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key));
        expected.Remove(key);
        var result = Previous(root, key);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && expected.SetEquals(Prove.TreeKeys(root, nameof(BranchNode.Key)));
    }

    [ProveFails("skipped: node induction: tree update must descend")]
    static bool InductionOnly(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key));
        expected.Remove(key);
        var result = Retry(root, key);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && expected.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }
}
