using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed record StackComparison(MethodRef Size, int Limit, MethodRef Reference, int[] Seeds) : NodeValue;

    // After IsTree, read the size bounds on each input. The comparison
    // can use a sequence projection or a recursive scalar reference.
    NodeFormula? ReadStackComparison(MethodRef spec, List<Instruction> code, int pos, string node, bool pair = false)
    {
        if (code.Count - pos < 20 || code[pos].Argument != 0 || code[pos + 1].Code != ILOpCode.Call)
            return null;
        var m = spec.M;
        Instruction Take() => pos < code.Count ? code[pos++] : throw BadNodeSpec();
        Callee Target(Instruction x) => world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        Callee CallAt()
        {
            var x = Take();
            if (x.Code != ILOpCode.Call) throw BadNodeSpec();
            return Target(x);
        }
        void Expect(ILOpCode op) { if (Take().Code != op) throw BadNodeSpec(); }
        void Assume()
        {
            if (CallAt() is not { HasThis: false, Key: "Prove::Assume(Boolean)Void" }) throw BadNodeSpec();
        }
        if (code[pos + 2].Code != Dup && !code[pos + 2].StoresLocal) return null;
        (MethodRef Measure, int Limit) Bound(int root)
        {
            if (Take().Argument != root || CallAt() is not { HasThis: false, Def: { } fn, Sig.ParameterTypes: [var arg],
                Sig.ReturnType: "Int64" } measure || arg != node || fn.M != m || !FoldMethod(measure)) throw BadNodeSpec();
            var save = Take();
            void LoadSize()
            {
                if (save.Code != Dup && (!save.StoresLocal || Take() is not { LoadsLocal: true } load ||
                    load.Local != save.Local)) throw BadNodeSpec();
            }
            LoadSize();
            Expect(Ldc_i4_0); Expect(Conv_i8); Expect(Cgt); Assume();
            LoadSize();
            if (IntLiteral(Take()) is not int limit || limit < 1) throw BadNodeSpec();
            Expect(Conv_i8); Expect(Cgt); Expect(Ldc_i4_0); Expect(Ceq); Assume();
            return (fn, limit);
        }
        var bounds = Bound(0);
        if (pair && Bound(1) != bounds) throw BadNodeSpec();
        MethodRef? ctor = null;
        if (pos < code.Count && code[pos].Code == Newobj)
        {
            var create = Target(Take());
            ctor = create.RequireDefinition();
            if (!IsCtor(ctor) || create.Sig.ParameterTypes.Length != 0) throw BadNodeSpec();
        }
        if (Take().Argument != 0 || pair && Take().Argument != 1 || Take() is not { Code: ILOpCode.Call or Callvirt } invoke)
            throw BadNodeSpec();
        var target = Target(invoke);
        if (target.Def?.M != m || !DirectHelper(target) || !target.HasThis && invoke.Code == Callvirt) throw BadNodeSpec();
        if (pair || target.Sig.ReturnType == "Int32[]")
            return new(target, ctor, ReadTreeValues(spec, code, pos, node, bounds.Measure, bounds.Limit, pair),
                null, KeyOperation.None);
        if (Take().Argument != 0) throw BadNodeSpec();
        var seeds = new List<int>();
        while (pos < code.Count && IntLiteral(code[pos]) is int value) { seeds.Add(value); pos++; }
        var reference = CallAt();
        Expect(Ceq); Expect(Ret);
        if (pos != code.Count || seeds.Count is < 1 or > 2 ||
            reference.HasThis || reference.Def?.M != m || !FoldMethod(reference) || reference.Sig.ReturnType != "Int32" ||
            !reference.Sig.ParameterTypes.SequenceEqual(new[] { node }.Concat(Enumerable.Repeat("Int32", seeds.Count))))
            throw BadNodeSpec();
        return new(target, ctor, new StackComparison(bounds.Measure, bounds.Limit, reference.RequireDefinition(),
            seeds.ToArray()), null, KeyOperation.None);
    }

    sealed partial class LinkProgram
    {
        // Both compilers leave the stack and accumulator in locals. Cut the
        // loop immediately after a successful pop. The empty exit may only
        // return the accumulator. All pushes in the loop are interpreted.
        sealed record WorkLoop(int Start, int End, int Stack, int Item, int Total, string Tuple, string[] Types, int? Resume);
        Callee ResolveWork(Instruction op) => proof.world.Resolve(method.M, MetadataTokens.EntityHandle(op.Operand));
        void Framework(Instruction op, string key, params string[] types)
        {
            var call = ResolveWork(op);
            proof.RequireFrameworkMember(call);
            if (!call.HasThis || call.Key != key || !call.TypeArgs.SequenceEqual(types) || call.MethodArgs.Length != 0)
                throw Bad(code.IndexOf(op));
        }

        WorkLoop ReadWorkLoop(string node, int[] seeds, int offset = 0, int? rootVertex = null)
        {
            int i = offset;
            Instruction Take() => i < code.Count ? code[i++] : throw Bad(0);
            Instruction Op(ILOpCode op) => Take() is var x && x.Code == op ? x : throw Bad(i - 1);
            int Bind() => Take() is { StoresLocal: true } x ? x.Local : throw Bad(i - 1);
            void LoadSlot(int slot)
            {
                if (Take() is not { LoadsLocal: true } x || x.Local != slot) throw Bad(i - 1);
            }
            string[] types = [node, .. Enumerable.Repeat("Int32", seeds.Length)];
            string name = (method.M.IsFSharp ? "System.Tuple`" : "System.ValueTuple`") + types.Length;
            string tuple = name + "<" + string.Join(",", types) + ">";
            Framework(Op(Newobj), StackType + "::.ctor()Void", tuple);
            int stack = Bind();
            LoadSlot(stack);
            var rootItem = Take();
            if (rootVertex.HasValue ? IntLiteral(rootItem) != rootVertex : Load(rootItem) != Input) throw Bad(i - 1);
            foreach (int seed in seeds)
                if (IntLiteral(Take()) != seed) throw Bad(i - 1);
            Framework(Op(Newobj), TupleInit(name, types.Length), types);
            Framework(Op(Callvirt), StackType + "::Push(!0)Void", tuple);
            Op(Ldc_i4_0);
            int total = Bind();
            int item, start, end;
            int? resume = null;
            if (i < code.Count && code[i].Code is Br or Br_s)
            {
                int guard = Take().Target;
                if (i >= code.Count) throw Bad(0);
                int pop = code[i].Pc;
                LoadSlot(stack);
                Framework(Op(Callvirt), StackType + "::Pop()!0", tuple);
                item = Bind();
                start = i;
                i = end = code.FindIndex(x => x.Pc == guard);
                if (end <= start) throw Bad(0);
                LoadSlot(stack);
                Framework(Op(Callvirt), StackType + "::get_Count()Int32", tuple);
                Op(Ldc_i4_0);
                if (Take() is not { Code: Bgt or Bgt_s } back || back.Target != pop) throw Bad(i - 1);
            }
            else
            {
                if (i >= code.Count) throw Bad(0);
                int guard = code[i].Pc;
                LoadSlot(stack);
                if (Take() is not { Code: Ldloca or Ldloca_s } address) throw Bad(i - 1);
                item = address.Operand;
                Framework(Op(Callvirt), TryPop, tuple);
                if (Take() is not { Code: Brfalse or Brfalse_s } empty) throw Bad(i - 1);
                start = i;
                i = end = code.FindIndex(x => x.Pc == empty.Target);
                if (end <= start) throw Bad(0);
                // A foreach inside TryPop leaves its protected region
                // directly to the next pop. ChildEnumerator validates it.
                if (rootVertex.HasValue && code[end - 1].Code == Endfinally) resume = guard;
                else if (rootVertex.HasValue || code[end - 1].Code is not (Br or Br_s)) throw Bad(0);
                // Every jump to the next pop ends this symbolic iteration.
                // No other edge may bypass the guard or enter the epilogue.
                for (int j = start; resume == null && j < end; j++)
                    if (code[j].Code.IsBranch())
                    {
                        if (code[j].Target == guard) code[j] = code[j] with { Target = empty.Target };
                        else if (code[j].Target >= empty.Target) throw Bad(j);
                    }
            }
            LoadSlot(total); Op(Ret);
            if (i != code.Count || total == item || stack == item || total == stack) throw Bad(0);
            return new(start, end, stack, item, total, tuple, types, resume);
        }

        static string TupleInit(string name, int count) =>
            name + "::.ctor(" + string.Join(",", Enumerable.Range(0, count).Select(i => "!" + i)) + ")Void";

        static Val Work(Val id, IEnumerable<Val> context) => new("pending", 0, null)
            { Items = TupleItems(new[] { id }.Concat(context)) };
        static Val[] Parts(Val work) => work.Items?.ToArray() ?? throw new Unsupported("expected a work item");
        static readonly Val WorkStack = new("stack", 0, null);

        // Each recursive call and Push records the entire tuple on this
        // branch. A child identity alone does not identify its contribution.
        List<Path> WorkPaths(WorkLoop? loop, string node, int other, HashSet<int> values,
            Val work, TreeCell? cell, Val total, Cond guard, Func<Val, Val>? recurse = null)
        {
            var args = Parts(work);
            var entry = new Path(guard, new(S, _ => Nil));
            if (loop == null)
                for (int i = 0; i < args.Length; i++) entry.Slots[Input - i] = args[i];
            else
            {
                entry.Slots[loop.Stack] = WorkStack;
                entry.Slots[loop.Item] = work;
                entry.Slots[loop.Total] = total;
            }
            Val Tuple(Path path)
            {
                var fields = new Val[args.Length - 1];
                for (int i = fields.Length - 1; i >= 0; i--)
                {
                    fields[i] = path.Pop();
                    if (fields[i].Width != 32) throw Bad(0);
                }
                var id = path.Pop();
                if (id.Width != 64 || cell == null || id != Nil && id != cell.Left && id != cell.Right)
                    throw new Unsupported("a tree fold must descend to a child");
                return Work(id, fields);
            }
            bool Execute(Path path, Instruction op)
            {
                int at = code.IndexOf(op);
                if (loop != null && (op.Argument >= 0 || op.Code is Starg or Starg_s || Store(op) == loop.Stack))
                    throw Bad(at);
                if (op.Code == Box && method.M.TypeName(MetadataTokens.EntityHandle(op.Operand)) == node &&
                    path.Stack.LastOrDefault()?.Width == 64) return true;
                if (op.Code == Ldfld)
                {
                    var owner = path.Pop();
                    if (loop != null && owner.Items != null)
                    {
                        string field = FieldName(method.M, op.Operand);
                        int index = 0;
                        while (index < args.Length && field != loop.Tuple + "::Item" + (index + 1)) index++;
                        if (index == args.Length || method.M.IsFSharp) throw Bad(at);
                        path.Stack.Add(Parts(owner)[index]);
                    }
                    else
                    {
                        if (cell == null || owner != args[0]) throw Bad(at);
                        path.Stack.Add(op.Operand == link ? cell.Left : op.Operand == other ? cell.Right :
                            values.Contains(op.Operand) ? cell.Key : throw Bad(at));
                    }
                }
                else if (loop == null && SelfCall(op))
                {
                    var next = Tuple(path);
                    if (Parts(next)[0] != Nil) path.Pending = path.Pending.Push(next);
                    path.Stack.Add(recurse!(next));
                }
                else if (loop != null && op.Code == Newobj)
                {
                    Framework(op, TupleInit(OpenName(loop.Tuple), args.Length), loop.Types);
                    path.Stack.Add(Tuple(path));
                }
                else if (loop != null && op.Code == Callvirt)
                {
                    Framework(op, StackType + "::Push(!0)Void", loop.Tuple);
                    var pushed = path.Pop();
                    if (path.Pop() != WorkStack || pushed.Items == null || cell == null ||
                        Parts(pushed)[0] is not { K: > 0 } child || child != cell.Left && child != cell.Right)
                        throw Bad(at);
                    path.Pending = path.Pending.Push(pushed);
                }
                else if (loop != null && op.Code == ILOpCode.Call && TupleItem(ResolveWork(op)) is >= 0 and var item)
                {
                    Framework(op, OpenName(loop.Tuple) + $"::get_Item{item + 1}()!{item}", loop.Types);
                    path.Stack.Add(Parts(path.Pop())[item]);
                }
                else return false;
                return true;
            }
            return FoldPaths(entry, null, node, other, null, 32, true, loop?.Start ?? 0, loop?.End ?? code.Count, loop == null, Execute);
        }

        Val TreeCount(RootCase<FoldPart> shape) => shape.Parts.Values.Aggregate(
            shape.Root == Nil ? Nil : Id(1), (n, part) => S.Binary("bvadd", n, part.Count));

        void VerifySize(MethodRef sizeFunction, int other, string node)
        {
            var measure = new LinkProgram(proof, sizeFunction, proof.NodeBody(sizeFunction), link, false);
            // Validate the spec's own size computation before using its bound.
            // The physical tree bounds the total count even outside the domain.
            var physical = Id(1UL << 61);
            FoldPart Size(string name)
            {
                var count = S.Fresh(name + "_count", 64);
                return new(count, count);
            }
            foreach (var shape in Unfold<FoldPart>([Size("left"), Size("right")], (_, p) =>
                S.And(Lt(Nil, p.Count), Le(p.Count, physical))))
            {
                Val count = TreeCount(shape);
                var path = new Path(S.And(shape.Guard, Le(count, physical)), new(S, _ => Nil)) { Slots = { [Input] = shape.Root } };
                var guard = path.Guard;
                var size = measure.FoldBody(path, shape, node, other, null, 64, true);
                if (proof.Feasible(S.And(guard, S.Not(Eq(size, count)))))
                    throw new Unsupported("cannot establish that the size function counts every node");
            }
        }

        public void VerifyStackComparison(StackComparison comparison, int other, string node)
        {
            var loop = ReadWorkLoop(node, comparison.Seeds);
            var model = new LinkProgram(proof, comparison.Reference, proof.NodeBody(comparison.Reference), link, false);
            VerifySize(comparison.Size, other, node);
            var m = method.M;
            var td = m.R.GetTypeDefinition(proof.world.Types[node]!.Value.H);
            var values = td.GetFields().Where(h =>
                !m.R.GetFieldDefinition(h).Attributes.HasFlag(FieldAttributes.Static) &&
                m.R.GetFieldDefinition(h).DecodeSignature(new TypeText(m), null) == "Int32")
                .Select(h => MetadataTokens.GetToken(h)).ToHashSet();
            if (values.Count > 1) throw new Unsupported("expected at most one integer field in a tree fold");
            if (proof.nativeWidth == 16 || proof.nativeWidth == 32 &&
                (ulong)comparison.Limit > StorageLimits.GrowthCount(4 * loop.Types.Length, MaxArrayLength))
                throw new Unsupported("cannot bound tree stack storage");
            treeQuery = booleanQuery = true;
            static Val Number(int value) => Smt.Const(unchecked((uint)value), 32);
            Val zero = Number(0), max = Id((uint)comparison.Limit);
            var seeds = comparison.Seeds.Select(Number).ToArray();
            Val AddValues(Val a, Val b) => S.Binary("bvadd", a, b);

            // Small real trees give replayable counterexamples. A failed
            // induction hypothesis alone never establishes an input failure.
            // Use observed contributions only to select an induction candidate.
            // Arithmetic inside a work item tells us nothing about the reduction.
            bool sum = true;
            void Replay(SampleTree tree, Func<int, int> value)
            {
                var cells = new Dictionary<Val, TreeCell>();
                Val Build(SampleTree? t)
                {
                    if (t == null) return Nil;
                    var id = Id((uint)t.Value + 1);
                    cells.Add(id, new(Number(value(t.Value)), Build(t.Left), Build(t.Right)));
                    return id;
                }
                string Show(SampleTree? t) => t == null ? "_" : $"{value(t.Value)},{Show(t.Left)},{Show(t.Right)}";
                example = model.example = $"preorder [{Show(tree)}]";
                var first = Work(Build(tree), seeds);
                var contributions = new Dictionary<Val, ulong>();
                Val Reference(Val item)
                {
                    var cell = cells.GetValueOrDefault(Parts(item)[0]);
                    var paths = model.WorkPaths(null, node, other, values, item, cell, zero, Cond.True, Reference);
                    if (paths is not [{ Result.K: not null } result]) throw new Unsupported("inconclusive reference replay");
                    contributions[Parts(item)[0]] = result.Result.K.Value;
                    return result.Result;
                }
                var expected = Reference(first);
                var pending = new Stack<Val>();
                pending.Push(first);
                Val actual = zero;
                int steps = 0;
                while (pending.TryPop(out var item))
                {
                    if (++steps > 16) throw new Unsupported("inconclusive stack replay");
                    var cell = cells[Parts(item)[0]];
                    var paths = WorkPaths(loop, node, other, values, item, cell, actual, Cond.True);
                    if (paths is not [var step] || step.Get(loop.Total).K == null)
                        throw new Unsupported("inconclusive stack replay");
                    ulong before = actual.K!.Value + contributions.GetValueOrDefault(Parts(item)[0]);
                    actual = step.Get(loop.Total);
                    ulong after = actual.K!.Value;
                    foreach (var next in step.Pending.Reverse())
                    {
                        after += contributions.GetValueOrDefault(Parts(next)[0]);
                        pending.Push(next);
                    }
                    if (before != after) sum = false;
                }
                Check(Cond.True, Eq(actual, expected), loop.End, $"wrong stack result (expected {expected.K}, returned {actual.K})");
            }
            for (int n = 1; n <= Math.Min(comparison.Limit, 3); n++)
                foreach (var tree in Shapes(0, n))
                {
                    Replay(tree!, i => i + 1);
                    if (failed) return;
                    Replay(tree!, _ => 0);
                    if (failed) return;
                }
            example = model.example = null;

            // A sum counts at most one per node. A maximum can also include
            // the path leading to this subtree. Zero-seeded context fields
            // are candidates for distances, the others range over all ints.
            // Whatever the samples suggested, prove the identity on empty
            // input, closure, and the reduction law for every symbolic step.
            Val Combine(Val a, Val b) => sum ? AddValues(a, b) : S.Ite(Lt(a, b), b, a);
            Val Wide(Val x) => S.Resize(x, 64, false);
            Val keyValue = S.Fresh("node_value", 32);
            Val depth = S.Fresh("ancestors", 64), total = S.Fresh("completed", 32);
            var context = seeds.Select((_, i) => S.Fresh("context_" + i, 32)).ToArray();
            Cond ValidContext(Val[] args, Val d)
            {
                Cond ok = Cond.True;
                for (int i = 0; i < args.Length; i++)
                    if (seeds[i].K == 0) ok = S.And(ok, Le(Wide(args[i]), d));
                return ok;
            }
            FoldPart Child(string name) => new(S.Fresh(name + "_size", 64), S.Fresh(name + "_result", 32));
            foreach (var shape in Unfold<FoldPart>([Child("a"), Child("b")], (_, p) =>
                S.And(Lt(Nil, p.Count), Le(p.Count, max))))
            {
                var input = Work(shape.Root, context);
                if (shape.Root == Nil)
                {
                    foreach (var empty in model.WorkPaths(null, node, other, values, input, null, zero, Cond.True))
                        Check(empty.Guard, Eq(empty.Result!, zero), 0, "reference must return zero on null");
                    continue;
                }
                var size = TreeCount(shape);
                var guard = S.And(shape.Guard, S.And(Le(depth, max), Le(AddValues(size, depth), max)));
                guard = S.And(guard, ValidContext(context, depth));
                var cell = new TreeCell(keyValue, shape.Children[0], shape.Children[1]);
                Val Answer(Val item) => shape.Parts.GetValueOrDefault(Parts(item)[0])?.Answer ?? zero;
                Val Bound(Val count, Val d) => sum ? count : AddValues(count, d);
                foreach (var part in shape.Parts.Values)
                    guard = S.And(guard, Le(Wide(part.Answer), Bound(part.Count, Inc(depth))));
                var initial = S.And(guard, Eq(depth, Nil));
                for (int i = 0; i < context.Length; i++) initial = S.And(initial, Eq(context[i], seeds[i]));
                proof._bodyPaths.Add(initial);

                var references = model.WorkPaths(null, node, other, values, input, cell, zero, guard, Answer);
                var allowed = S.And(guard, Le(sum ? AddValues(Wide(total), size) : Wide(total), max));
                var steps = WorkPaths(loop, node, other, values, input, cell, total, allowed);
                // Removing the parent and pushing each non-null child once
                // decreases the sum of pending subtree sizes by exactly one.
                Dictionary<Val, Val[]> Children(Path path)
                {
                    var children = new Dictionary<Val, Val[]>();
                    foreach (var item in path.Pending)
                    {
                        var args = Parts(item);
                        if (!shape.Parts.ContainsKey(args[0]) || !children.TryAdd(args[0], args[1..]))
                            throw new Unsupported("expected one visit to each immediate child");
                    }
                    if (children.Count != shape.Parts.Count) throw new Unsupported("missing child in a tree fold");
                    return children;
                }
                foreach (var reference in references)
                {
                    var expected = Children(reference);
                    Check(reference.Guard, Le(Wide(reference.Result!), Bound(size, depth)), 0, "unbounded tree result");
                    foreach (var args in expected.Values)
                        Check(reference.Guard, ValidContext(args, Inc(depth)), 0, "child context exceeds its depth");
                    foreach (var step in steps)
                    {
                        var path = S.And(reference.Guard, step.Guard);
                        var pushed = Children(step);
                        foreach (var (child, args) in expected)
                            for (int i = 0; i < args.Length; i++)
                                Check(path, Eq(args[i], pushed[child][i]), loop.Start, "wrong child context");
                        Val updated = step.Get(loop.Total);
                        var room = sum ? AddValues(Wide(updated), Dec(size)) : Wide(updated);
                        Check(path, Le(room, max), loop.End, "unbounded stack accumulator");
                        Val after = step.Pending.Aggregate(updated, (result, item) => Combine(result, Answer(item)));
                        Check(path, Eq(after, Combine(total, reference.Result!)), loop.End, "wrong stack reduction");
                    }
                }
            }
        }
    }
}
