sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // Replay complete traversals on small trees before induction. The
        // actual table flows through siblings. The reference instead passes
        // immutable sequences, evaluating Count once per element.
        bool ReplayBranches(int limit, BranchVisitor visitor, LinkProgram model, string node, int other, int key)
        {
            var actual = visitor.Program;
            Val zero = Scalar(0);
            static string Show(SampleTree? t) => t == null ? "_" : $"{t.Value},{Show(t.Left)},{Show(t.Right)}";
            foreach (var (tree, n, target) in new (SampleTree Tree, int Size, int Target)[] {
                (new(0), 1, 0), (new(1), 1, 1), (new(-1), 1, 1),
                (new(1, new(-1)), 2, 0), (new(-1, null, new(2)), 2, 1),
                (new(0, new(0), new(0)), 3, 0), (new(1, new(2), new(3)), 3, 3),
                (new(0, new(0, new(0))), 3, 0), (new(int.MaxValue, new(1)), 2, int.MinValue) })
            {
                if (n > limit) continue;
                example = actual.example = model.example = $"preorder [{Show(tree)}], parameter {target}";
                var table = new HeapField(S, k => S.FromCond(Eq(k, Nil)));
                Val Visit(SampleTree? t, Val arg, Val before, Val[]? history)
                {
                    if (t == null) return zero;
                    var cell = new TreeCell(Scalar(t.Value), Id(2), Id(3));
                    var args = new BranchInput(node, other, key, arg, before, cell);
                    SampleTree? Child(Val id) => id == cell.Left ? t.Left : t.Right;
                    if (history == null)
                    {
                        var block = actual.VisitBranch(visitor, args, new(Cond.True, table), new(),
                            (path, child, parameter, next, _) =>
                            {
                                table = path.Heap;
                                var value = Visit(Child(child), parameter, next, null);
                                path.Heap = table;
                                return value;
                            });
                        table = block.Heap;
                        return block.Result!;
                    }
                    var expected = model.VisitBranch(null, args, new(Cond.True, table), new(),
                        (_, child, parameter, next, item) => Visit(Child(child), parameter, next, [.. history, item!]),
                        (path, filter, end, parameter) => history.Aggregate(zero, (total, start) =>
                            S.Binary("bvadd", total, model.EvaluateFilter(filter, path, start, end, parameter))));
                    return expected.Result!;
                }
                var a = Visit(tree, Scalar(target), Nil, null);
                var b = Visit(tree, Scalar(target), Nil, [Nil]);
                if (a.K == null || b.K == null) throw new Unsupported("inconclusive branch replay");
                if (a.K != b.K)
                {
                    Check(Cond.True, Cond.False, 0, $"wrong recursive count (expected {(int)b.K}, returned {(int)a.K})");
                    return true;
                }
            }
            example = actual.example = model.example = null;
            return false;
        }
    }
}
