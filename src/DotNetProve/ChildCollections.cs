using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        const string ChildList = "System.Collections.Generic.List`1";
        const string Iterator = ChildList + "/Enumerator";

        IntegerView[]? childLocalViews;
        IntegerView ChildLocalView(int slot)
        {
            if (childLocalViews == null)
            {
                var m = method.M;
                var body = m.Pe.GetMethodBody(m.R.GetMethodDefinition(method.H).RelativeVirtualAddress);
                childLocalViews = body.LocalSignature.IsNil ? [] :
                    m.R.GetStandaloneSignature(body.LocalSignature).DecodeLocalSignature(new TypeText(m), null)
                        .Select(type => type switch
                        {
                            "Int32" => IntegerView.Signed,
                            "UInt32" => IntegerView.Unsigned,
                            _ => IntegerView.Unknown
                        }).ToArray();
            }
            return (uint)slot < childLocalViews.Length ? childLocalViews[slot] : throw Bad(0);
        }

        Callee ChildMember(Instruction x)
        {
            if (x.Code is not (ILOpCode.Call or Callvirt)) throw Bad(code.IndexOf(x));
            var target = proof.world.Resolve(method.M, MetadataTokens.EntityHandle(x.Operand));
            proof.RequireFrameworkMember(target);
            return target;
        }

        // Only the compiler's List<T>.Enumerator disposal is effect-free
        // here. Check its entire protected region, including the leave.
        // No other use of the enumerator local can observe the abstraction.
        int? ChildEnumerator(string node, bool list, int? resume = null)
        {
            var m = method.M;
            var body = m.Pe.GetMethodBody(m.R.GetMethodDefinition(method.H).RelativeVirtualAddress);
            if (body.ExceptionRegions.IsEmpty) return null;
            Unsupported Invalid() => new("expected a List child loop with only enumerator disposal");
            if (!list || body.ExceptionRegions is not [{ Kind: ExceptionRegionKind.Finally } region] ||
                header < 3 || condition != test + 2 || condition + 6 >= code.Count ||
                code[header - 2] is not { StoresLocal: true } store ||
                code[header - 1].Pc != region.TryOffset || code[condition].Code is not (Brtrue or Brtrue_s) ||
                code[condition + 1] is not { Code: Leave or Leave_s } leave ||
                leave.End != region.TryOffset + region.TryLength || leave.End != region.HandlerOffset ||
                region.HandlerOffset + region.HandlerLength != code[condition + 6].Pc ||
                leave.Target != (resume ?? code[condition + 6].Pc) ||
                code[condition + 3] is not { Code: Constrained } constraint ||
                m.TypeName(MetadataTokens.EntityHandle(constraint.Operand)) != $"{Iterator}<{node}>" ||
                ChildMember(code[condition + 4]).Key != "System.IDisposable::Dispose()Void" ||
                code[condition + 5].Code != Endfinally) throw Invalid();

            int slot = store.Local;
            foreach (int i in new[] { header, test, condition + 2 })
                if (code[i].Code is not (Ldloca or Ldloca_s) || code[i].Local != slot) throw Invalid();
            void Expect(int i, string key)
            {
                var target = ChildMember(code[i]);
                if (target.Key != key || target.TypeArgs is not [var arg] || arg != node)
                    throw new Unsupported("unexpected child enumerator member " + target.Key);
            }
            Expect(header - 3, ChildList + "::GetEnumerator()" + Iterator + "<!0>");
            Expect(header + 1, Iterator + "::get_Current()!0");
            Expect(test + 1, Iterator + "::MoveNext()Boolean");
            for (int i = 0; i < code.Count; i++)
            {
                var x = code[i];
                if (x.Local == slot && i != header - 2 && i != header && i != test && i != condition + 2)
                    throw Invalid();
                if (x.Code.IsBranch() && x.Target >= store.Pc && x.Target < code[condition + 6].Pc &&
                    i != header - 1 && i != condition && !(i >= header + 2 && i < test &&
                        x.Target > x.Pc && x.Target <= code[test].Pc)) throw Invalid();
            }
            code[condition + 1] = leave with { Code = Br };
            return slot;
        }

        // One level of the tree. Each slot either holds null or owns a
        // disjoint strict subtree. The loop summary follows the orientation
        // of one arbitrary original child, even after reversing the parent.
        sealed partial class ChildSequence(LinkProgram program, string node, bool list, bool mirror, int? enumerator)
        {
            Smt S => program.S;
            static Val Number(int n) => Smt.Const((uint)n, 32);
            static Val Zero => Number(0);
            static Val One => Number(1);
            static Val Collection => Id(ulong.MaxValue);
            Val count = Zero, probe = Zero, parent = Nil;
            Func<Val, Val> original = null!;
            Func<Val, Val?>? replay;
            Val[]? concrete;
            Val Plus(Val a, Val b) => S.Binary("bvadd", a, b);
            Val Minus(Val a, Val b) => S.Binary("bvsub", a, b);
            Val Reflected(Val index) => Minus(Minus(count, One), index);
            Cond Equal(Val a, Val b) => program.Eq(a, b);
            Cond Less(Val a, Val b) => program.Lt(a, b);
            Cond Same(Cond a, Cond b) => Equal(S.FromCond(a), S.FromCond(b));
            Cond Toggle(Cond a, Cond b) => S.Or(S.And(a, S.Not(b)), S.And(S.Not(a), b));
            void Require(Path st, Cond valid, int at, string reason) => program.RequireStep(st, valid, at, reason);

            Val Entry(Path st, Val index, int at)
            {
                if (index.Width != 32) throw program.Bad(at);
                Require(st, Less(index, Size(st)), at, "child index outside collection");
                if (st.Guard.K == false) return Nil;
                return st.View?.Read(index) ?? original(st.ReverseSlots ? Reflected(index) : index);
            }

            void Arithmetic(Path st, ILOpCode op, int at)
            {
                var b = st.Pop();
                var a = st.Pop();
                if (a.Width != 32 || b.Width != 32) throw program.Bad(at);
                bool add = op is Add or Add_ovf or Add_ovf_un;
                var result = add ? Plus(a, b) : Minus(a, b);
                bool checkedOp = op is not (Add or Sub);
                if (checkedOp || program.checkChildOverflow)
                {
                    // Plain add/sub have no unsigned opcode. A declared
                    // local is evidence even during concrete playback.
                    var destination = at + 1 < program.ChildCode.Count &&
                        program.ChildCode[at + 1] is { StoresLocal: true } store
                        ? program.ChildLocalView(store.Local) : IntegerView.Unknown;
                    var views = checkedOp ? ScalarLayout.ViewOf(op is Add_ovf or Sub_ovf)
                        : OverflowMath.Views(a.View, b.View, destination);
                    void Check(bool signed)
                    {
                        Val Wide(Val v) => S.Resize(v, 64, signed);
                        var exact = add ? Plus(Wide(a), Wide(b)) : Minus(Wide(a), Wide(b));
                        var fits = Equal(Wide(result), exact);
                        string reason = $"child index arithmetic overflows ({IntegerName(32, signed)})";
                        if (checkedOp) Require(st, fits, at, reason);
                        else program.Check(st.Guard, fits, at, reason);
                    }
                    if ((views & IntegerView.Signed) != 0) Check(true);
                    if ((views & IntegerView.Unsigned) != 0) Check(false);
                    result = result with { View = views };
                }
                st.Stack.Add(result);
            }

            bool Execute(Path st, Instruction x)
            {
                int at = program.ChildCode.IndexOf(x);
                void PopCollection()
                {
                    if (st.Pop() != Collection) throw program.Bad(at);
                }
                void Access(bool write)
                {
                    var value = write ? st.Pop() : null;
                    var index = st.Pop();
                    PopCollection();
                    var child = Entry(st, index, at);
                    if (!write) st.Stack.Add(child);
                    else if (st.View != null) Replace(st, index, child, value!, at);
                    // Identity-preserving stores also work on covariant arrays.
                    else if (concrete != null)
                    {
                        if (st.Guard.K == true)
                            concrete[(int)(st.ReverseSlots ? Reflected(index) : index).K!.Value] = value!;
                    }
                    else Require(st, Equal(value!, child), at, "child store must preserve the selected identity");
                }
                if (program.inPlaceEdit && x.Code == Ret)
                {
                    st.Stack.Add(parent);
                    return false;
                }
                if (program.HasReceiver && x.Code == Ldarg_0) st.Stack.Add(Receiver);
                else if (x.Code is Starg or Starg_s) throw program.Bad(at);
                else if (program.checkChildOverflow && program.Load(x) is int slotIndex &&
                    st.Get(slotIndex) is { Width: 32 } scalar)
                {
                    // The only scalar parameters in child specs are int indices.
                    var view = x.LoadsLocal ? program.ChildLocalView(slotIndex) : IntegerView.Signed;
                    st.Stack.Add(scalar with { View = view });
                }
                else if (IntLiteral(x) is int n) st.Stack.Add(Number(n));
                // Comparing a uint index to an int Count promotes both to long.
                else if (Editing && x.Code is Conv_u8 or Conv_i8)
                {
                    var value = st.Pop();
                    if (value.Width != 32) throw program.Bad(at);
                    st.Stack.Add(S.Resize(value, 64, x.Code == Conv_i8));
                }
                else if (x.Code is Add or Sub or Add_ovf or Sub_ovf or Add_ovf_un or Sub_ovf_un)
                {
                    Arithmetic(st, x.Code, at);
                }
                else if (x.Code == Ldfld && x.Operand == program.ChildField)
                {
                    var owner = st.Pop();
                    if (owner != parent && owner != Nil) throw program.Bad(at);
                    Require(st, S.NonZero(owner), at, "null child collection receiver");
                    st.Stack.Add(Collection);
                }
                else if (!list && x.Code == Ldlen && at + 1 < program.ChildCode.Count &&
                    program.ChildCode[at + 1].Code is Conv_i4 or Brtrue or Brtrue_s or Brfalse or Brfalse_s)
                {
                    PopCollection();
                    st.Stack.Add(Size(st) with { View = IntegerView.Signed });
                }
                else if (!list && x.Code == Conv_i4 && at > 0 && program.ChildCode[at - 1].Code == Ldlen) { }
                else if (!list && x.Code is Ldelem_ref or Stelem_ref) Access(x.Code == Stelem_ref);
                else if (program.SelfCall(x))
                {
                    if (Editing)
                    {
                        if (Edit != ChildEdit.RemoveEverywhere)
                            throw new Unsupported("recursive child edits need a recursive postcondition");
                        var arg = st.Pop();
                        if (replay != null && arg.K != position.K) st.Guard = Cond.False;
                        else Require(st, Equal(arg, position), at, "recursive child index must be preserved");
                        if (st.Guard.K == false) return true;
                    }
                    var child = st.Pop();
                    if (program.HasReceiver) st.Pop(receiver: true);
                    if (child.Width != 64 || child == Collection) throw program.Bad(at);
                    if (replay != null)
                    {
                        if (parent == Nil || child == parent || replay(child) is not { } result) st.Guard = Cond.False;
                        else if (!program.inPlaceEdit) st.Stack.Add(result);
                        return true;
                    }
                    Require(st, S.And(S.NonZero(parent), S.Not(Equal(parent, child))), at,
                        "recursive call must descend to a child");
                    if (mirror)
                    {
                        var hit = S.And(S.NonZero(child), Equal(child, original(probe)));
                        st.ProbeFlipped = Toggle(st.ProbeFlipped, hit);
                    }
                    else if (Editing)
                    {
                        var hit = S.And(Retained(), Equal(child, original(probe)));
                        Require(st, S.Not(S.And(hit, st.ProbeFlipped)), at, "retained child already processed");
                        st.ProbeFlipped = S.Or(st.ProbeFlipped, hit);
                    }
                    if (!program.inPlaceEdit) st.Stack.Add(child);
                }
                else if (enumerator is int slot && (at == program.header || at == program.test))
                {
                    // Validated ldloca. Current and MoveNext use the slot directly.
                    if (x.Local != slot) throw program.Bad(at);
                }
                else if (enumerator != null && at == program.header - 3)
                {
                    PopCollection();
                    st.Stack.Add(Zero);
                }
                else if (enumerator is int current && at == program.header + 1)
                {
                    var index = st.Get(current);
                    st.Stack.Add(Entry(st, index, at));
                    st.Slots[current] = Plus(index, One);
                }
                else if (enumerator is int next && at == program.test + 1)
                {
                    if (st.Written) Require(st, Cond.False, at, "list modified during enumeration");
                    st.Stack.Add(S.FromCond(Less(st.Get(next), Size(st))));
                }
                else if (x.Code is ILOpCode.Call or Callvirt)
                {
                    var member = program.ChildMember(x);
                    if (!list && member.Key == "System.Array::Reverse(!!0[])Void`1" &&
                        member.MethodArgs is [var type] && type == node)
                    {
                        PopCollection();
                        Reverse(st);
                    }
                    else if (list && member.TypeArgs is [var item] && item == node)
                    {
                        bool enumerating = enumerator != null && at >= program.header && at < program.test;
                        if (enumerating && member.Key is ChildList + "::Reverse()Void" or ChildList + "::set_Item(Int32,!0)Void"
                            or ChildList + "::RemoveAt(Int32)Void" or ChildList + "::Insert(Int32,!0)Void" or ChildList + "::Add(!0)Void")
                        {
                            if (replay == null) throw new Unsupported("list mutation inside a child enumeration");
                            st.Written = true;
                        }
                        switch (member.Key)
                        {
                            case ChildList + "::get_Count()Int32":
                                PopCollection();
                                st.Stack.Add(Size(st) with { View = IntegerView.Signed });
                                break;
                            case ChildList + "::get_Item(Int32)!0": Access(false); break;
                            case ChildList + "::set_Item(Int32,!0)Void": Access(true); break;
                            case ChildList + "::RemoveAt(Int32)Void" when Editing:
                                var index = st.Pop();
                                PopCollection();
                                Splice(st, index, null, at);
                                break;
                            case ChildList + "::Insert(Int32,!0)Void" when Editing:
                            case ChildList + "::Add(!0)Void" when Editing:
                                var child = st.Pop();
                                var where = member.Sig.ParameterTypes.Length == 1 ? Size(st) : st.Pop();
                                PopCollection();
                                Splice(st, where, child, at);
                                break;
                            case ChildList + "::Reverse()Void":
                                PopCollection();
                                Reverse(st);
                                break;
                            default: throw new Unsupported("unsupported child list call " + member.Key);
                        }
                    }
                    else throw new Unsupported("unsupported child collection call " + member.Key);
                }
                else return false;
                return true;
            }

            Path Start(Cond guard)
            {
                var start = new Path(guard, new(S, _ => Nil)) { Slots = new() { [Input] = parent } };
                if (Editing)
                {
                    start.View = new(count, original);
                    start.Slots[Second] = position;
                    if (HasSubtree) start.Slots[Third] = incoming;
                }
                return start;
            }

            void Finish(Path end)
            {
                int at = end.ReturnedAt;
                program.Check(end.Guard, Equal(end.Result!, parent), at, "wrong tree root");
                if (Editing) { CheckEdit(end); return; }
                if (end.ReverseSlots != mirror)
                    program.Check(end.Guard, program.Le(count, One), at, "wrong order of child slots");
                var occupied = S.And(Less(probe, count), S.NonZero(original(probe)));
                program.Check(end.Guard, Same(end.ProbeFlipped, mirror ? occupied : Cond.False),
                    at, "wrong transformation of a child subtree");
            }

            public void Prove(bool empty, Val k)
            {
                parent = empty ? Nil : Id(1);
                count = empty ? Zero : S.Fresh("child_count", 32);
                probe = empty ? Zero : S.Fresh("child_slot", 32);
                original = i => empty ? Nil : S.Ite(S.Name($"(occupied {i.Smt})"),
                    S.Binary("bvadd", S.Resize(i, 64, false), Id(2)), Nil);
                var domain = S.And(program.Le(count, Number(int.MaxValue)), S.Or(Equal(probe, Zero), Less(probe, count)));
                if (Editing && list) domain = S.And(domain, Less(count, Number(int.MaxValue)));
                if (program.requirePosition) domain = S.And(domain, ValidPosition());
                program.RecordShape(domain);
                foreach (var start in program.WalkEntry(Start(domain), Execute))
                {
                    if (start.Result != null) { Finish(start); continue; }
                    var test = program.test;
                    var modified = program.ChildCode[program.header..(program.condition + 1)]
                        .Where(x => x.StoresLocal).Select(x => x.Local).ToHashSet();
                    if (enumerator is int iter) modified.Add(iter);
                    if (modified.Where(i => start.Slots.TryGetValue(i, out var v) && v.Width == 32)
                        .ToArray() is not [var counter])
                        throw new Unsupported("expected one child loop counter");

                    // Induction on the number of completed steps. Forget
                    // every other written local before checking the body.
                    bool descending = start.Get(counter).K != 0;
                    var limit = Size(start);
                    Val Cursor(Val steps) => descending ? Minus(Minus(limit, One), steps) : steps;
                    Cond Processed(Val steps)
                    {
                        if (Edit == ChildEdit.RemoveEverywhere) return Visited(limit, steps, descending);
                        if (!mirror) return Cond.False;
                        var ordinal = descending != start.ReverseSlots ? Reflected(probe) : probe;
                        return S.And(S.And(Less(probe, count), S.NonZero(original(probe))), Less(ordinal, steps));
                    }
                    program.Check(start.Guard, Equal(start.Get(counter), Cursor(Zero)), test, "child loop start");
                    program.Check(start.Guard, Same(start.ProbeFlipped, Processed(Zero)), test, "initial child state");
                    var cut = start.Copy(S.And(start.Guard, program.Le(k, limit)));
                    foreach (var local in modified) cut.Slots.Remove(local);
                    cut.Slots[counter] = Cursor(k);
                    cut.ProbeFlipped = Processed(k);
                    foreach (var step in program.WalkBlock(cut, test, Execute))
                    {
                        if (step.Result != null) { Finish(step); continue; }
                        var next = Plus(k, One);
                        var progress = S.And(Less(k, limit), Equal(step.Get(counter), Cursor(next)));
                        program.Check(step.Guard, progress, test, "child traversal must advance one position");
                        if (step.ReverseSlots != start.ReverseSlots || step.View != start.View)
                            program.Check(step.Guard, Cond.False, test, "child order changes during traversal");
                        program.Check(step.Guard, Same(step.ProbeFlipped, Processed(next)), test,
                            "child traversal must transform the visited prefix");
                    }
                }
            }

            // Only fully executed trees yield counterexamples. In each
            // replay one child has two distinct leaves, making a missed
            // visit or a second reversal observable by identity.
            public void Samples()
            {
                if (Editing) { EditSamples(); return; }
                void Test(int size, int marked, bool sparse = false)
                {
                    var root = size < 0 ? Nil : Id(1);
                    var heap = new Dictionary<Val, Val[]>();
                    Val Make(int n)
                    {
                        var id = Id((uint)heap.Count + 1);
                        var slots = new Val[n];
                        heap.Add(id, slots);
                        for (int i = 0; i < n; i++)
                            slots[i] = sparse && id == root && i == 0 ? Nil : Make(id == root && i == marked ? 2 : 0);
                        return id;
                    }
                    if (size >= 0) Make(size);
                    var expected = heap.ToDictionary(p => p.Key,
                        p => mirror ? p.Value.Reverse().ToArray() : p.Value.ToArray());
                    string rootShape = size == 1 ? "root with one child slot" : $"root with {size} child slots";
                    program.example = size < 0 ? "null tree" : rootShape +
                        (sparse ? ", slot 0 is null" : "") + (marked < 0 ? "" : $", child {marked} has two leaves");
                    int calls = 0;
                    Val? Visit(Val current)
                    {
                        if (++calls > 128) return null;
                        Val[] slots = current == Nil ? [] : heap[current];
                        var level = new ChildSequence(program, node, list, mirror, enumerator)
                        {
                            parent = current, count = Number(slots.Length), original = i => slots[(int)i.K!.Value],
                            replay = Visit, concrete = slots
                        };
                        var paths = program.WalkEntry(level.Start(Cond.True), level.Execute);
                        for (int k = 0; k <= slots.Length + 2 && paths is [var path]; k++)
                        {
                            if (path.Result != null)
                            {
                                if (path.ReverseSlots) Array.Reverse(slots);
                                return path.Result;
                            }
                            paths = program.WalkBlock(path, program.test, level.Execute);
                        }
                        return null;
                    }
                    if (Visit(root) is not { } result) return;
                    int end = program.ChildCode.Count - 1;
                    program.Check(Cond.True, Equal(result, root), end, "wrong tree root");
                    foreach (var (id, slots) in heap)
                    {
                        if (slots.SequenceEqual(expected[id])) continue;
                        var children = slots.Where(child => child != Nil).ToArray();
                        string issue = children.Distinct().Count() != children.Length ? "repeated child identity" :
                            id == root ? "wrong order of child slots" : "wrong order of grandchildren";
                        program.Check(Cond.True, Cond.False, end, issue);
                    }
                }
                Test(-1, -1);
                for (int n = 0; n <= 4 && !program.failed; n++)
                    for (int i = -1; i < n && !program.failed; i++) Test(n, i);
                if (!program.failed) Test(2, 1, sparse: true);
                // Probe explicit index boundaries without bounding the induction.
                foreach (int i in program.ChildCode.Select(IntLiteral).OfType<int>().Where(i => i is >= 4 and < 64).Distinct())
                    if (!program.failed) Test(i + 1, i);
                program.example = null;
            }
        }

        bool checkChildOverflow;
        int ChildField => link;
        List<Instruction> ChildCode => code;
        void RecordShape(Cond guard) => proof._bodyPaths.Add(guard);

        public void VerifyChildren(string node, bool list, bool mirror, bool noOverflow,
            ChildEdit edit, bool validPosition, bool inPlace, bool sealedNode)
        {
            childEdit = edit;
            requirePosition = validPosition;
            inPlaceEdit = inPlace;
            covariantChildren = !list && !sealedNode;
            checkChildOverflow = noOverflow;
            recursive = paired = true;
            ReadLoopCut();
            if (header >= 0 && (header == 0 || test <= header || code[header - 1].Code is not (Br or Br_s)))
                throw new Unsupported("expected a child traversal with an entry test");
            var traversal = new ChildSequence(this, node, list, mirror, ChildEnumerator(node, list));
            traversal.Samples();
            if (failed) return;
            S.Defs.Append("(declare-fun occupied ((_ BitVec 32)) Bool)\n");
            var steps = S.Fresh("child_steps", 32);
            traversal.PrepareEdit();
            if (!validPosition) traversal.Prove(true, steps);
            traversal.Prove(false, steps);
        }
    }
}
