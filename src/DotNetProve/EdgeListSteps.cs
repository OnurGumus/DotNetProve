using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // Run one adjacency entry, including the implementations of scalar
        // helpers. Only the count and pending work survive the iteration.
        List<Path> EdgeBlock(Path entry, EdgeScan scan, int depth)
        {
            if (depth > 4) throw new Unsupported("nested calls in an edge scan");
            bool Execute(Path path, Instruction op)
            {
                int at = code.IndexOf(op);
                if (op.Code is Starg or Starg_s or Ldc_i8 or Conv_i8 or Ldnull) throw Bad(at);
                if (op.Argument >= 0)
                {
                    if (depth == 0) throw Bad(at);
                    path.Stack.Add(path.Get(Input - op.Argument));
                }
                else if (op.Code == Newobj && depth == 0)
                {
                    Framework(op, TupleInit(OpenName(scan.Loop.Tuple), 2), "Int32", "Int32");
                    var parent = path.Pop();
                    var vertex = path.Pop();
                    if (vertex.Width != 32 || parent.Width != 32) throw Bad(at);
                    path.Stack.Add(Work(vertex, [parent]));
                }
                else if (op.Code == Callvirt && depth == 0)
                {
                    Framework(op, StackType + "::Push(!0)Void", scan.Loop.Tuple);
                    var item = path.Pop();
                    if (path.Pop() != WorkStack || item.Items == null) throw Bad(at);
                    path.Pending = path.Pending.Push(item);
                }
                else if (op.Code == ILOpCode.Call)
                {
                    var types = ResolveWork(op).Sig.ParameterTypes.ToArray();
                    if (types.Length is < 1 or > 8 || types.Any(t => t != "Int32")) throw Bad(at);
                    var helper = SequenceHelper(op, "Int32", types);
                    var frame = new Path(path.Guard, path.Heap);
                    for (int j = types.Length - 1; j >= 0; j--)
                    {
                        var value = path.Pop();
                        if (value.Width != 32) throw Bad(at);
                        frame.Slots[Input - j] = value;
                    }
                    helper.example = example;
                    Val result = Scalar(0);
                    foreach (var branch in helper.EdgeBlock(frame, scan, depth + 1))
                    {
                        if (branch.Result is not { Width: 32 } value) throw Bad(at);
                        result = S.Ite(branch.Guard, value, result);
                    }
                    failed |= helper.failed;
                    path.Stack.Add(result);
                }
                else return false;
                return true;
            }
            return FoldPaths(entry, null, "", 0, null, 32, true, depth == 0 ? scan.Start : 0,
                depth == 0 ? scan.End : code.Count, depth != 0, Execute);
        }

        List<Path> EdgeStep(EdgeScan scan, Cond guard, Val total, Val u, Val parent, Val v, int column)
        {
            int label = column == 0 ? scan.ForwardLabel : scan.ReverseLabel;
            var entry = new Path(guard, new(S, _ => Nil))
            {
                Slots = { [scan.Loop.Total] = total, [scan.Loop.Stack] = WorkStack, [scan.Vertex] = u,
                    [scan.Parent] = parent, [scan.Neighbor] = v, [scan.Label] = column == label ? u : v }
            };
            return EdgeBlock(entry, scan, 0);
        }

        public void VerifyEdgeList(int limit, int parentColumn)
        {
            var scan = ReadEdgeList();
            ReplayEdges(scan, limit, parentColumn);
            if (failed) return;
            example = null;
            var n = S.Fresh("vertices", 32);
            var u = S.Fresh("vertex", 32);
            var v = S.Fresh("neighbor", 32);
            var p = S.Fresh("parent", 32);
            var total = S.Fresh("count", 32);
            var size = S.And(Le(Scalar(1), n), Le(n, Scalar(limit)));
            proof._bodyPaths.Add(size);
            if (limit == 1) return;
            var edges = S.Binary("bvsub", n, Scalar(1));
            var valid = S.And(size, S.And(S.And(Lt(u, n), Lt(v, n)), S.Not(Eq(u, v))));
            var root = Eq(u, Scalar(0));
            valid = S.And(valid, S.Or(S.And(root, Eq(p, Scalar(-1))),
                S.And(S.Not(root), S.And(Lt(p, n), S.Not(Eq(p, u))))));

            // A tree has a unique path to the root. The parent entry
            // schedules nothing. Each other entry is the unique discovery
            // of a child, consuming one of n-1 edges. Thus every vertex is
            // popped once and a child scan has at most n-2 prior charges.
            foreach (bool back in new[] { false, true })
            for (int column = 0; column < 2; column++)
            {
                var before = S.And(valid, back ? Eq(p, v) : S.And(S.Not(Eq(p, v)), S.Not(Eq(v, Scalar(0)))));
                before = S.And(before, back ? Le(total, edges) : Lt(total, edges));
                var expected = !back && column == parentColumn ? S.Binary("bvadd", total, Scalar(1)) : total;
                foreach (var step in EdgeStep(scan, before, total, u, p, v, column))
                {
                    var push = back ? (step.Pending.IsEmpty ? Cond.True : Cond.False) :
                        step.Pending.Count() == 1 && Parts(step.Pending.Peek()) is [var child, var from]
                        ? S.And(Eq(child, v), Eq(from, u)) : Cond.False;
                    Check(step.Guard, push, scan.Start, "wrong child or parent scheduled");
                    Check(step.Guard, Eq(step.Get(scan.Loop.Total), expected), scan.Start, "wrong edge count");
                }
            }
        }

        // Replay both orientations of a single edge before attempting
        // induction. A failed induction step alone is not a counterexample.
        void ReplayEdges(EdgeScan scan, int limit, int parentColumn)
        {
            if (limit < 2) return;
            for (int column = 0; column < 2; column++)
            {
                example = $"n = 2, edges = [[{column},{1 - column}]]";
                var work = new Stack<(int Vertex, int Parent)>();
                work.Push((0, -1));
                var count = Scalar(0);
                int pops = 0;
                while (work.TryPeek(out var item))
                {
                    if (++pops > 4 || item.Vertex is < 0 or > 1) break;
                    work.Pop();
                    var paths = EdgeStep(scan, Cond.True, count, Scalar(item.Vertex), Scalar(item.Parent),
                        Scalar(1 - item.Vertex), column ^ item.Vertex);
                    if (failed) return;
                    if (paths is not [{ Guard.K: true } step]) throw Bad(scan.Start);
                    count = step.Get(scan.Loop.Total);
                    foreach (var entry in step.Pending.Reverse())
                    {
                        if (Parts(entry) is not [{ K: ulong next }, { K: ulong parent }]) throw Bad(scan.Start);
                        work.Push(((int)next, (int)parent));
                    }
                }
                if (work.Count != 0) continue;
                Check(Cond.True, Eq(count, Scalar(column == parentColumn ? 1 : 0)), scan.Start, "wrong edge count");
                if (failed) return;
            }
        }
    }
}
