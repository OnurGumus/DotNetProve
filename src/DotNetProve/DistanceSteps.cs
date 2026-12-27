using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        static readonly Val Board = new("grid", 0, null), SeenGrid = new("marks", 0, null),
            BoardRow = new("grid row", 0, null), SeenRow = new("mark row", 0, null),
            PositionArray = new("position", 0, null), WaveQueue = new("queue", 0, null),
            Captures = new("captures", 0, null), CaptureAddress = new("capture address", 0, null),
            RemainingRef = new("remaining ref", 0, null), LatestRef = new("latest ref", 0, null);
        const int Tile = -108, SeenTile = -109;
        enum Wave { Seed, Pop, Visit, Finish, Helper }
        sealed record Point(Val Rows, Val Cols, Val R, Val C, Val D, Val Value, Val Seen, Val Left, Val Last);
        static Val Triple(Val r, Val c, Val d) => Work(r, [c, d]);
        Cond Inside(Point p) => S.And(Lt(p.R, p.Rows), Lt(p.C, p.Cols));

        // Bind all captures at every call. The coordinates and timestamp
        // are recorded for comparison with the neighbours of the popped
        // point. Verify the callee separately for an arbitrary destination.
        Val[] VisitArgs(DistanceLoop loop, Point p, bool single) =>
            loop.Owner != null ? [p.R, p.C, p.D, CaptureAddress] :
            single ? [Board, WaveQueue, SeenGrid, p.Rows, p.R, p.C, p.D] :
            [Board, WaveQueue, p.Rows, p.Cols, RemainingRef, LatestRef, p.R, p.C, p.D];

        List<Path> DistanceStep(DistanceLoop loop, bool single, Wave phase, Point p, Cond guard)
        {
            var entry = new Path(guard, new(S, _ => Nil));
            var slots = entry.Slots;
            slots[CellsSlot] = Board; slots[MarksSlot] = SeenGrid; slots[QueueSlot] = WaveQueue;
            slots[Heights] = p.Rows; slots[Widths] = p.Cols;
            slots[Tile] = p.Value; slots[SeenTile] = p.Seen;
            slots[LeftSlot] = p.Left; slots[TimeSlot] = p.Last;
            if (phase == Wave.Visit)
            {
                var visitor = loop.Visitor ?? throw new Unsupported("missing neighbour operation");
                var body = proof.NodeBody(visitor);
                var helper = new LinkProgram(proof, visitor, body, 0, false) { example = example };
                var results = helper.DistanceBlock(loop, single, phase, p, entry, VisitArgs(loop, p, single),
                    0, body.Count, true);
                failed |= helper.failed;
                return results;
            }
            if (loop.Closure >= 0) slots[loop.Closure] = Captures;
            foreach (var (slot, role) in loop.Locals)
                slots[slot] = role switch { LeftSlot => RemainingRef, TimeSlot => LatestRef, _ => slots[role] };
            if (loop.Answer >= 0) slots[loop.Answer] = phase == Wave.Finish ? p.D : Scalar(-1);
            if (phase == Wave.Pop) slots[loop.Item] = Triple(p.R, p.C, p.D);
            if (phase == Wave.Seed && !single) { slots[loop.Row] = p.R; slots[loop.Column] = p.C; }
            var args = single ? new[] { Board, PositionArray } : [Board];
            return phase switch
            {
                Wave.Seed => DistanceBlock(loop, single, phase, p, entry, args, loop.Start, loop.End, false),
                Wave.Pop => DistanceBlock(loop, single, phase, p, entry, args, loop.Pop, loop.Back, null),
                Wave.Finish => DistanceBlock(loop, single, phase, p, entry, args, loop.Exit, code.Count, true),
                _ => throw Bad(0)
            };
        }

        List<Path> DistanceBlock(DistanceLoop loop, bool single, Wave phase, Point p, Path entry,
            Val[] args, int from, int to, bool? returns)
        {
            var m = method.M;
            bool Execute(Path st, Instruction op)
            {
                int at = code.IndexOf(op);
                void Expect(Val v) { if (st.Pop() != v) throw Bad(at); }
                void Push(Val v) => st.Stack.Add(v);
                void Require(Cond condition) => RequireStep(st, condition, at, "invalid grid access");
                void Column()
                {
                    Expect(p.C);
                    Require(Inside(p));
                }
                void Write(int role, Val v)
                {
                    if (single || v.Width != 32 || role is not (LeftSlot or TimeSlot) ||
                        phase != Wave.Visit && !(phase == Wave.Seed && role == LeftSlot)) throw Bad(at);
                    st.Slots[role] = v;
                }
                if (op.Argument >= 0)
                {
                    int arg = op.Argument - (instance ? 1 : 0);
                    if ((uint)arg >= args.Length) throw Bad(at);
                    Push(args[arg]);
                    return true;
                }
                switch (op.Code)
                {
                    case Ldloca or Ldloca_s when phase is Wave.Seed or Wave.Pop && op.Operand == loop.Closure:
                        Push(CaptureAddress);
                        break;
                    case Ldfld:
                    {
                        var owner = st.Pop();
                        if (owner == Captures || owner == CaptureAddress)
                        {
                            if (!loop.Fields.TryGetValue(op.Operand, out int role) ||
                                phase == Wave.Pop && role is LeftSlot or TimeSlot) throw Bad(at);
                            Push(st.Get(role));
                        }
                        else
                        {
                            string name = FieldName(m, op.Operand);
                            int index = Array.FindIndex(new[] { 1, 2, 3 }, j => name == loop.Triple + "::Item" + j);
                            if (m.IsFSharp || index < 0 || owner.Items == null) throw Bad(at);
                            Push(Parts(owner)[index]);
                        }
                        break;
                    }
                    case Stfld:
                    {
                        var value = st.Pop(); Expect(CaptureAddress);
                        Write(loop.Fields.GetValueOrDefault(op.Operand), value);
                        break;
                    }
                    case Ldelem or Ldelem_ref when phase == Wave.Visit || phase == Wave.Seed && !single:
                    {
                        Expect(p.R);
                        var grid = st.Pop();
                        if (grid != Board && !(single && grid == SeenGrid)) throw Bad(at);
                        string type = grid == SeenGrid ? "Boolean[]" : single ? "Char[]" : "Int32[]";
                        if (op.Code == Ldelem && m.TypeName(MetadataTokens.EntityHandle(op.Operand)) != type) throw Bad(at);
                        Require(Lt(p.R, p.Rows));
                        Push(grid == Board ? BoardRow : SeenRow);
                        break;
                    }
                    case Ldlen:
                        Expect(BoardRow); Push(p.Cols);
                        break;
                    case Conv_i4 when at > 0 && code[at - 1].Code == Ldlen: break;
                    case Ldelem_i4 when phase == Wave.Seed && single:
                    {
                        var idx = st.Pop(); Expect(PositionArray);
                        Push(idx.K switch { 0 => p.R, 1 => p.C, _ => throw Bad(at) });
                        break;
                    }
                    case Ldelem_i4 when !single:
                    case Ldelem_u2 when single:
                        Column(); Expect(BoardRow); Push(st.Get(Tile));
                        break;
                    case Ldelem_u1 when single:
                        Column(); Expect(SeenRow); Push(st.Get(SeenTile));
                        break;
                    case Stelem_i4 when !single && phase is Wave.Helper or Wave.Visit:
                    case Stelem_i1 when single && phase is Wave.Helper or Wave.Visit:
                    {
                        var v = st.Pop(); Column(); Expect(single ? SeenRow : BoardRow);
                        if (v.Width != 32 || single && v.K is not (0 or 1)) throw Bad(at);
                        st.Slots[single ? SeenTile : Tile] = v;
                        break;
                    }
                    case Newobj when phase == Wave.Visit || phase == Wave.Seed && !single:
                    {
                        Framework(op, TupleInit(OpenName(loop.Triple), 3), "Int32", "Int32", "Int32");
                        var d = st.Pop(); var c = st.Pop(); var r = st.Pop();
                        if (r.Width != 32 || c.Width != 32 || d.Width != 32) throw Bad(at);
                        Push(Triple(r, c, d));
                        break;
                    }
                    case Callvirt when phase == Wave.Visit || phase == Wave.Seed && !single:
                    {
                        Framework(op, QueueType + "::Enqueue(!0)Void", loop.Triple);
                        var triple = st.Pop(); Expect(WaveQueue);
                        if (triple.Items == null || !st.Pending.IsEmpty) throw Bad(at);
                        st.Pending = st.Pending.Push(triple);
                        break;
                    }
                    case ILOpCode.Call:
                    {
                        var call = ResolveWork(op);
                        if (m.IsFSharp && TupleItem(call) is >= 0 and var item)
                        {
                            Framework(op, OpenName(loop.Triple) + $"::get_Item{item + 1}()!{item}", "Int32", "Int32", "Int32");
                            Push(Parts(st.Pop())[item]);
                            break;
                        }
                        if (call.Key is CellType + "::get_contents()!0" or CellType + "::set_contents(!0)Void")
                        {
                            if (phase is Wave.Pop or Wave.Helper) throw Bad(at);
                            bool read = call.Sig.ReturnType != "Void";
                            RefCell(call, read ? "get_contents()!0" : "set_contents(!0)Void");
                            var value = read ? null : st.Pop();
                            var cell = st.Pop();
                            int role = cell == RemainingRef ? LeftSlot : cell == LatestRef ? TimeSlot : throw Bad(at);
                            if (read) Push(st.Get(role)); else Write(role, value!);
                            break;
                        }
                        if (call.HasThis || call.Def is not { } fn || fn.M != m || phase == Wave.Helper ||
                            call.MethodArgs.Length != 0 || call.TypeArgs.Length != 0) throw Bad(at);
                        var argv = new Val[call.Sig.ParameterTypes.Length];
                        for (int j = argv.Length - 1; j >= 0; --j) argv[j] = st.Pop();
                        if (call.Sig.ReturnType == "Void")
                        {
                            if (phase != Wave.Pop && !(phase == Wave.Seed && single)) throw Bad(at);
                            if (m.IsFSharp ? !proof.FoldMethod(call) :
                                DeclaringType(fn) != DeclaringType(method) ||
                                call.Sig.ParameterTypes is not ["Int32", "Int32", "Int32", var env] || env != loop.Owner + "&")
                                throw Bad(at);
                            int offset = m.IsFSharp ? argv.Length - 3 : 0;
                            if (offset < 0 || argv.Length < 3) throw Bad(at);
                            var point = p with { R = argv[offset], C = argv[offset + 1], D = argv[offset + 2] };
                            if (!argv.SequenceEqual(VisitArgs(loop, point, single)) ||
                                point.R.Width != 32 || point.C.Width != 32 || point.D.Width != 32) throw Bad(at);
                            loop.Visitor ??= fn;
                            if (loop.Visitor != fn) throw Bad(at);
                            st.Pending = st.Pending.Push(Triple(point.R, point.C, point.D));
                            break;
                        }
                        if (!proof.FoldMethod(call) || call.Sig.ReturnType is not ("Boolean" or "Int32")) throw Bad(at);
                        var helperBody = proof.NodeBody(fn);
                        var helper = new LinkProgram(proof, fn, helperBody, 0, false) { example = example };
                        var frame = new Path(st.Guard, st.Heap)
                        {
                            Slots = { [Tile] = st.Get(Tile), [SeenTile] = st.Get(SeenTile) }
                        };
                        var results = helper.DistanceBlock(loop, single, Wave.Helper, p, frame, argv, 0, helperBody.Count, true);
                        failed |= helper.failed;
                        Val Merge(Func<Path, Val> get) => results.Skip(1).Aggregate(get(results[0]),
                            (value, branch) => S.Ite(branch.Guard, get(branch), value));
                        st.Guard = results.Select(x => x.Guard).Aggregate((a, b) => S.Or(a, b));
                        st.Slots[Tile] = Merge(x => x.Get(Tile));
                        st.Slots[SeenTile] = Merge(x => x.Get(SeenTile));
                        Push(Merge(x => x.Result!));
                        break;
                    }
                    case Ret when phase == Wave.Visit:
                        Push(Scalar(0));
                        return false;
                    case Starg or Starg_s or Ldc_i8 or Conv_i8: throw Bad(at);
                    default: return false;
                }
                return true;
            }
            var paths = FoldPaths(entry, null, "", 0, null, 32, true, from, to, returns, Execute);
            if (paths.Count == 0) throw new Unsupported("no complete grid path");
            return paths;
        }
    }
}
