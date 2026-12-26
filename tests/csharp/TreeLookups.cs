#nullable enable

public class TreeLookups
{
    // Keep the original argument and descend with a separate cursor.
    bool Find(BranchNode? root, int key)
    {
        var p = root;
        while (p != null)
        {
            if (p.Key > key) p = p.A;
            else if (p.Key < key) p = p.B;
            else return true;
        }
        return false;
    }

    [Prove, NoThrow]
    static bool LookupByCursor(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        var keys = Prove.TreeKeys(root, nameof(BranchNode.Key));
        bool expected = keys.Contains(key);
        return expected == new TreeLookups().Find(root, key);
    }

    static BranchNode? Locate(BranchNode? p, int key)
    {
        while (p != null)
        {
            if (p.Key == key) return p;
            p = p.Key < key ? p.B : p.A;
        }
        return null;
    }

    [Prove, NoThrow]
    static bool LookupReference(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        bool present = Prove.TreeKeys(root, nameof(BranchNode.Key)).Contains(key);
        var result = Locate(root, key);
        return result == null ? !present : present && result.Key == key;
    }

    // Membership alone would accept the old root on every successful search.
    static BranchNode? OldRoot(BranchNode? root, int key)
    {
        var p = root;
        while (p != null)
        {
            if (p.Key == key) return root;
            p = p.Key < key ? p.B : p.A;
        }
        return null;
    }

    [ProveFails("wrong tree node")]
    static bool WrongReference(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        bool present = Prove.TreeKeys(root, nameof(BranchNode.Key)).Contains(key);
        var result = OldRoot(root, key);
        return result == null ? !present : present && result.Key == key;
    }

    [ProveFails("skipped: expected a node snapshot")]
    static bool InvertedMiss(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        bool present = Prove.TreeKeys(root, nameof(BranchNode.Key)).Contains(key);
        var result = Locate(root, key);
        return result == null ? present : present && result.Key == key;
    }

    static bool OnlyLeft(BranchNode? p, int key)
    {
        while (p != null)
        {
            if (p.Key == key) return true;
            p = p.A;
        }
        return false;
    }

    [ProveFails("wrong tree predicate")]
    static bool WrongDescent(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key)).Contains(key);
        return OnlyLeft(root, key) == expected;
    }

    // Outside the witness sample, membership alone cannot prove progress.
    static bool Stuck(BranchNode? p, int key)
    {
        while (p != null)
        {
            if (p.Key == key) return true;
            if (key != 42) p = key < p.Key ? p.A : p.B;
        }
        return false;
    }

    [ProveFails("skipped: node induction: tree query must descend")]
    static bool NonDescendingLookup(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key)).Contains(key);
        return Stuck(root, key) == expected;
    }

    BranchNode Put(BranchNode? p, int key)
    {
        if (p == null) return new BranchNode { Key = key };
        if (p.Key == key) return p;
        if (p.Key < key) p.B = Put(p.B, key);
        else p.A = Put(p.A, key);
        return p;
    }

    [Prove, NoThrow]
    static bool InsertByValue(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key));
        var alias = expected;
        alias.Add(key);
        var result = new TreeLookups().Put(root, key);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && expected.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }

    static BranchNode Duplicate(BranchNode? p, int key)
    {
        if (p == null) return new BranchNode { Key = key };
        if (key <= p.Key) p.A = Duplicate(p.A, key);
        else p.B = Duplicate(p.B, key);
        return p;
    }

    [ProveFails("expected [0], returned [0,0]")]
    static bool DuplicateLeaf(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key));
        expected.Add(key);
        var result = Duplicate(root, key);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && expected.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }

    // After insertion the returned subtree may be as large as the input.
    static BranchNode Twice(BranchNode? p, int key)
    {
        if (p == null) return new BranchNode { Key = key };
        if (key < p.Key) p.A = Twice(Twice(p.A, key), key);
        else if (key > p.Key) p.B = Twice(p.B, key);
        return p;
    }

    [ProveFails("skipped: node induction: insertion must descend")]
    static bool ReinsertResult(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key));
        expected.Add(key);
        var result = Twice(root, key);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && expected.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }

    [ProveFails("skipped: expected a node snapshot")]
    static bool UneditedInsertion(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key));
        var other = Prove.TreeKeys(root, nameof(BranchNode.Key));
        other.Add(key);
        var result = new TreeLookups().Put(root, key);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && expected.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }

    class WithCycle
    {
        public WithCycle? Left, Right;
        public int Key;
        public WithCycle() { Left = this; }
    }

    static WithCycle Build(WithCycle? p, int key)
    {
        if (p == null) return new WithCycle { Key = key };
        if (key < p.Key) p.Left = Build(p.Left, key);
        else if (key > p.Key) p.Right = Build(p.Right, key);
        return p;
    }

    [ProveFails("skipped: expected an empty constructor")]
    static bool NonEmptyConstructor(WithCycle? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(WithCycle.Left), nameof(WithCycle.Right)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(WithCycle.Key)));
        var expected = Prove.TreeKeys(root, nameof(WithCycle.Key));
        expected.Add(key);
        var result = Build(root, key);
        return Prove.StrictlyIncreasingInOrder(result, nameof(WithCycle.Key))
            && expected.SetEquals(Prove.TreeKeys(result, nameof(WithCycle.Key)));
    }
}
