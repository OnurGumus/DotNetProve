using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        static readonly Val GraphInput = new("adjacency", 0, null), GraphRow = new("neighbors", 0, null),
            GraphMarks = new("visited", 0, null);
        const int Marked = -20;
        enum Phase { Seed, Edge, Return }
        sealed record GraphPoint(Val Size, Val From, Val To, Val Edge, Phase Phase);

        // Project the mark array onto one arbitrary destination. All reads
        // and writes, including in helpers, must use that very index. This
        // also proves that this step cannot clear any other vertex's mark.
        List<Path> GraphBlock(Path entry, GraphPoint point, int from, int to, int depth = 0)
        {
            if (depth > 4) throw new Unsupported("nested calls in a graph traversal");
            bool Execute(Path path, Instruction op)
            {
                int at = code.IndexOf(op);
                void Expect(Val value) { if (path.Pop() != value) throw Bad(at); }
                switch (op.Code)
                {
                    case Ldelem_u1 when point.Phase != Phase.Return:
                        Expect(point.To); Expect(GraphMarks);
                        path.Stack.Add(path.Get(Marked));
                        break;
                    case Stelem_i1 when point.Phase == Phase.Edge:
                        var mark = path.Pop();
                        if (mark.K is not (0 or 1)) throw Bad(at);
                        Expect(point.To); Expect(GraphMarks);
                        path.Slots[Marked] = mark;
                        break;
                    case Ldelem_ref or Ldelem when point.Phase == Phase.Edge:
                        if (op.Code == Ldelem && method.M.TypeName(MetadataTokens.EntityHandle(op.Operand)) != "Int32[]")
                            throw Bad(at);
                        Expect(point.From); Expect(GraphInput);
                        path.Stack.Add(GraphRow);
                        break;
                    case Ldelem_i4 when point.Phase == Phase.Edge:
                        Expect(point.To); Expect(GraphRow);
                        path.Stack.Add(point.Edge);
                        break;
                    case Callvirt when ResolveWork(op).Key == VertexCount:
                        Framework(op, VertexCount, Neighbors);
                        Expect(GraphInput);
                        path.Stack.Add(point.Size);
                        break;
                    case Callvirt when point.Phase == Phase.Edge:
                        Framework(op, StackType + "::Push(!0)Void", "Int32");
                        var item = path.Pop();
                        Expect(WorkStack);
                        path.Pending = path.Pending.Push(item);
                        break;
                    case ILOpCode.Call:
                    {
                        var call = ResolveWork(op);
                        var types = call.Sig.ParameterTypes;
                        if (call.HasThis || call.Def is not { } fn || fn.M != method.M ||
                            types.Length is < 1 or > 3 || call.Sig.ReturnType is not ("Int32" or "Boolean") ||
                            !proof.FoldMethod(call)) throw Bad(at);
                        var frame = new Path(path.Guard, path.Heap) { Slots = { [Marked] = path.Get(Marked) } };
                        for (int k = types.Length - 1; k >= 0; --k)
                        {
                            var value = path.Pop();
                            if (types[k] switch
                                {
                                    "Boolean[]" => value != GraphMarks,
                                    "Int32" or "Boolean" => value.Width != 32,
                                    _ => true
                                }) throw Bad(at);
                            frame.Slots[Input - k] = value;
                        }
                        var body = proof.NodeBody(fn);
                        var helper = new LinkProgram(proof, fn, body, 0, false) { example = example };
                        if (helper.GraphBlock(frame, point, 0, body.Count, depth + 1) is not
                            [{ Result: { Width: 32 } result } step] || !step.Pending.IsEmpty) throw Bad(at);
                        path.Slots[Marked] = step.Get(Marked);
                        path.Guard = step.Guard;
                        path.Stack.Add(result);
                        failed |= helper.failed;
                        break;
                    }
                    case Starg or Starg_s or Ldc_i8 or Conv_i8: throw Bad(at);
                    default: return false;
                }
                return true;
            }
            return FoldPaths(entry, null, "", 0, null, 32, true, from, to,
                depth != 0 || point.Phase == Phase.Return, Execute);
        }

        List<Path> GraphStep(GraphScan scan, GraphPoint point, Cond guard, Val count, bool marked)
        {
            var path = new Path(guard, new(S, _ => Nil))
            {
                Slots = { [Input] = GraphInput, [scan.Total] = count, [Marked] = Scalar(marked ? 1 : 0) }
            };
            if (scan.Size >= 0) path.Slots[scan.Size] = point.Size;
            if (point.Phase == Phase.Return) return GraphBlock(path, point, scan.Finish, code.Count);
            path.Slots[scan.Marks] = GraphMarks;
            if (point.Phase == Phase.Seed)
            {
                path.Slots[scan.Seed] = point.To;
                return GraphBlock(path, point, scan.CountStart, scan.CountEnd);
            }
            path.Slots[scan.Work] = WorkStack;
            path.Slots[scan.Item] = point.From;
            path.Slots[scan.Neighbor] = point.To;
            return GraphBlock(path, point, scan.EdgeStart, scan.EdgeEnd);
        }

        public void VerifyGraph(GraphResult result, int limit)
        {
            bool components = result == GraphResult.Components;
            var scan = ReadGraph(components);
            ReplayGraph(scan, result, limit);
            if (failed) return;
            example = null;
            Val zero = Scalar(0), one = Scalar(1);
            Val n = S.Fresh("vertices", 32), u = S.Fresh("source", 32), v = S.Fresh("destination", 32);
            Val count = S.Fresh("graph_counter", 32);
            Cond size = S.And(Le(one, n), Le(n, Scalar(limit)));
            proof._bodyPaths.Add(size);

            // Use the number of vertices still outside the search for both
            // conventions, whether the implementation counts up or down.
            var reached = scan.CountsReached ? count : S.Binary("bvsub", n, count);
            var missing = scan.CountsReached ? S.Binary("bvsub", n, count) : count;
            var valid = S.And(Le(count, n), components ? Le(one, count) : Lt(missing, n));

            // Between floods all marks are whole components. A new seed
            // counts just once and has at most its index many prior groups.
            foreach (bool marked in new[] { false, true })
            {
                if (components)
                {
                    var seed = new GraphPoint(n, v, v, zero, Phase.Seed);
                    var before = S.And(size, S.And(Lt(v, n), Le(count, v)));
                    var expected = marked ? count : S.Binary("bvadd", count, one);
                    foreach (var path in GraphStep(scan, seed, before, count, marked))
                        Check(path.Guard, S.And(Eq(path.Get(scan.Total), expected), Le(expected, n)),
                            scan.CountStart, "wrong component increment");
                }
                // For a directed list each enumerated value is an edge.
                // A matrix visits all columns, including absent edges.
                for (int bit = components ? 0 : 1; bit <= 1; ++bit)
                {
                    var edge = new GraphPoint(n, u, v, Scalar(bit), Phase.Edge);
                    var before = S.And(size, S.And(Lt(u, n), Lt(v, n)));
                    before = S.And(before, valid);
                    if (!marked && !components) before = S.And(before, Lt(zero, missing));
                    bool add = bit == 1 && !marked;
                    foreach (var step in GraphStep(scan, edge, before, count, marked))
                    {
                        var expected = !components && add
                            ? S.Binary(scan.CountsReached ? "bvadd" : "bvsub", count, one) : count;
                        Check(step.Guard, Eq(step.Get(scan.Total), expected), scan.EdgeStart, "wrong discovery count");
                        Check(step.Guard, Eq(step.Get(Marked), marked || add ? one : zero),
                            scan.EdgeStart, "wrong discovery mark");
                        var push = add && step.Pending.Count() == 1 ? Eq(step.Pending.Peek(), v) :
                            !add && step.Pending.IsEmpty ? Cond.True : Cond.False;
                        Check(step.Guard, push, scan.EdgeStart, "wrong scheduled vertex");
                    }
                }
            }
            // Apply the same closure induction as a grid flood. For a
            // directed search the old set is empty and active means reachable
            // from the source. Every push consumes one previously unmarked
            // vertex. A pop scans a finite row, so the stack must empty.
            proof.CheckFrontier((path, holds, why, _) => Check(path, holds, scan.EdgeStart, why), code[scan.EdgeStart].Pc);
            var finish = new GraphPoint(n, zero, zero, zero, Phase.Return);
            var exits = S.And(size, valid);
            var answer = result switch
            {
                GraphResult.All => S.FromCond(Eq(missing, zero)),
                GraphResult.Count => reached,
                _ => count
            };
            foreach (var path in GraphStep(scan, finish, exits, count, false))
                Check(path.Guard, Eq(path.Result!, answer), scan.Finish, "wrong graph result");
        }
    }
}
