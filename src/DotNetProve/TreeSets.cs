using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // An arbitrary probe represents a universally quantified key.
        // Every nonempty subtree contains its two extrema and can contain
        // any subset of the intervening integers.
        record TreeContents(Cond Contains) : HeapSummary;
        sealed record TreePart(Val Min, Val Max, Cond Contains) : TreeContents(Contains);
        Val treeProbe = Nil;
        static Val Extreme => Id(4);
        bool followLeft;

        // Summarize a repeated descent along one link. Verify the guard,
        // assignment and back edge, with no entry into the middle. Each
        // step enters a strict subtree and preserves the same extremum.
        void ReadDescent()
        {
            ReadLoopCut();
            if (header < 0) return;
            jump = header - 1;
            exit = condition + 1;
            if (jump < 0 || exit >= code.Count || code[jump].Code is not (Br or Br_s) ||
                test != header + 3 || condition != test + 2 || code[condition].Code is not (Brtrue or Brtrue_s) ||
                Load(code[header]) is not int slot || Store(code[header + 2]) != slot || Load(code[test]) != slot ||
                code[header + 1] is not { Code: Ldfld } step || code[test + 1] is not { Code: Ldfld } guard ||
                step.Operand != guard.Operand || step.Operand != link && step.Operand != rightLink ||
                code.Any(x => x != code[jump] && x != code[condition] && x.Code.IsBranch() &&
                    x.Target >= code[header].Pc && x.Target <= code[condition].Pc))
                throw new Unsupported("expected a cursor following the same child link until null");
            cursor = slot;
            followLeft = step.Operand == link;
        }

        void Descend(Path st)
        {
            var start = st.Get(cursor);
            if (start == Nil)
            {
                Check(st.Guard, Cond.False, test, "dereferences null during descent");
                st.Guard = Cond.False;
                return;
            }
            if (example != null)
            {
                var field = followLeft ? st.Heap : st.Right!;
                var seen = new HashSet<Val>();
                while (field.Read(start) != Nil)
                {
                    if (!seen.Add(start))
                    {
                        Check(st.Guard, Cond.False, test, "cycle during descent");
                        st.Guard = Cond.False;
                        return;
                    }
                    start = field.Read(start);
                }
                st.Slots[cursor] = start;
                return;
            }
            if (st.Frame!.Summary(start) is not TreePart subtree)
                throw new Unsupported("expected descent from an unchanged child subtree");
            st.Extreme = (start, followLeft ? subtree.Min : subtree.Max);
            st.Slots[cursor] = Extreme;
        }

        bool TreeSetOp(Path st, Instruction x)
        {
            if (instance && x.Code == Ldarg_0)
            {
                st.Stack.Add(Receiver);
                return true;
            }
            if (IntLiteral(x) is int literal)
            {
                st.Stack.Add(Smt.Const((uint)literal, 32));
                return true;
            }
            if (SelfCall(x))
            {
                var remove = st.Pop();
                var child = st.Pop();
                if (instance) st.Pop(receiver: true);
                if (example != null) SampleTreeCall(st, child, remove, code.IndexOf(x));
                else
                {
                    const string invalid = "tree update must descend to a live child or its result";
                    if (child == Nil)
                        ApplySummary(st, [], null, code.IndexOf(x), invalid);
                    else if (st.Frame!.Summary(child) is TreeContents before)
                    {
                        var after = S.And(before.Contains, S.Not(Eq(treeProbe, remove)));
                        ApplySummary(st, [child], new TreeContents(after), code.IndexOf(x), invalid, nullable: true);
                    }
                    else RequireStep(st, Cond.False, code.IndexOf(x), invalid);
                }
                return true;
            }
            // An extremum cursor can alias its starting node.
            if (example == null && x.Code.IsBranch())
            {
                int count = x.Code switch
                {
                    Br or Br_s => 0,
                    Brtrue or Brtrue_s or Brfalse or Brfalse_s => 1,
                    _ => 2
                };
                if (st.Stack.TakeLast(count).Any(v => v == Extreme))
                    throw new Unsupported("identity test on an abstract tree reference");
            }
            if (x.Code is not (Ldfld or Stfld)) return false;
            var value = x.Code == Stfld ? st.Pop() : null;
            var id = st.Pop();
            if (id == Nil)
            {
                Check(st.Guard, Cond.False, code.IndexOf(x), "dereferences null");
                st.Guard = Cond.False;
                return true;
            }
            if (example == null && id != root)
            {
                if (id == Extreme && value == null && x.Operand == keyField &&
                    st.Extreme is { } cursor && !st.Frame!.Stale(cursor.Owner))
                    st.Stack.Add(cursor.Key);
                else throw new Unsupported("field access inside an abstract tree update");
                return true;
            }
            var field = x.Operand == link ? st.Heap : x.Operand == rightLink ? st.Right! :
                x.Operand == keyField ? st.Keys! : throw Bad(code.IndexOf(x));
            if (value == null) st.Stack.Add(field.Read(id));
            else if (x.Operand == link) st.Heap = field.Write(id, value);
            else if (x.Operand == rightLink) st.Right = field.Write(id, value);
            else st.Keys = field.Write(id, value);
            return true;
        }

        List<Path> UpdatePaths(Path st) => Run(st, 0, code.Count, true, TreeSetOp,
            summarizeLoop: header < 0 ? null : Descend);

        void CheckTreeSet(Path st, Val probe, Cond expected)
        {
            // Consume each disjoint subtree at most once. Only the
            // recursive result can stand for its consumed input. Any
            // discarded keys must still satisfy the set equation below.
            var used = new HashSet<Val>();
            Cond Contains(Val id)
            {
                if (id == Nil) return Cond.False;
                if (!used.Add(id) || st.Frame!.Summary(id) is not TreeContents tree)
                {
                    Check(st.Guard, Cond.False, st.ReturnedAt, "shared, cyclic or stale subtree");
                    return Cond.False;
                }
                return tree.Contains;
            }
            Cond actual;
            if (root != Nil && st.Result == root)
            {
                var key = st.Keys!.Read(root);
                var a = Contains(st.Heap.Read(root));
                var b = Contains(st.Right!.Read(root));
                Check(S.And(st.Guard, a), S.Compare("bvslt", probe, key), st.ReturnedAt, "left key out of order");
                Check(S.And(st.Guard, b), S.Compare("bvslt", key, probe), st.ReturnedAt, "right key out of order");
                actual = S.Or(Eq(probe, key), S.Or(a, b));
            }
            else actual = Contains(st.Result!);
            Check(st.Guard, Eq(S.FromCond(actual), S.FromCond(expected)), st.ReturnedAt, "wrong tree key set");
        }

        public void VerifyTreeSet(int other, int key)
        {
            paired = recursive = true;
            rightLink = other;
            keyField = key;
            ReadDescent();
            SampleTreeSets();
            if (failed) return;
            example = null;

            var value = S.Fresh("root_key", 32);
            var remove = S.Fresh("remove_key", 32);
            var probe = treeProbe = S.Fresh("probe_key", 32);
            TreePart Unknown(string name) => new(S.Fresh(name + "_min", 32),
                S.Fresh(name + "_max", 32), S.FreshBool(name + "_contains"));
            var l = Unknown("left");
            var r = Unknown("right");
            Cond ValidChild(int index, TreePart part)
            {
                var bounds = index == 0 ? S.Compare("bvslt", part.Max, value) :
                    S.Compare("bvslt", value, part.Min);
                var inside = S.And(Ordered(part.Min, probe), Ordered(probe, part.Max));
                var endpoint = S.Or(Eq(probe, part.Min), Eq(probe, part.Max));
                return S.And(S.And(Ordered(part.Min, part.Max), bounds),
                    S.And(S.Or(S.Not(part.Contains), inside), S.Or(S.Not(endpoint), part.Contains)));
            }
            foreach (var shape in Unfold<TreePart>([l, r], ValidChild))
            {
                root = shape.Root;
                var guard = shape.Guard;
                var before = root == Nil ? Cond.False : Eq(probe, value);
                foreach (var part in shape.Parts.Values) before = S.Or(before, part.Contains);
                var left = shape.Children[0];
                var right = shape.Children[1];
                var expected = S.And(before, S.Not(Eq(probe, remove)));
                var entry = new Path(guard, new(S, _ => left))
                {
                    Frame = shape.Open(),
                    Right = new(S, _ => right), Keys = new(S, _ => value),
                    Slots = new() { [Input] = root, [Second] = remove }
                };
                proof._bodyPaths.Add(guard);
                foreach (var path in UpdatePaths(entry)) CheckTreeSet(path, probe, expected);
            }
        }
    }
}
