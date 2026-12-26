using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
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
        sealed record FreshLeaf : HeapSummary;
        KeyOperation keyOperation;
        Val treeProbe = Nil;
        static Val Extreme => Id(4);
        bool followLeft, negateQuery;

        // Summarize a repeated descent along one link. Verify the guard,
        // assignment and back edge, with no entry into the middle. Each
        // step enters a strict subtree and preserves the same extremum.
        void ReadDescent()
        {
            ReadLoopCut();
            if (header >= 0) ValidateDescent();
        }

        void ValidateDescent()
        {
            jump = header - 1;
            exit = condition + 1;
            if (jump < 0 || exit >= code.Count || code[jump].Code is not (Br or Br_s) ||
                test != header + 3 || code[jump].Target != code[test].Pc || condition != test + 2 || code[condition].Code is not (Brtrue or Brtrue_s) ||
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

        void ValidateLeaves(string node)
        {
            foreach (var x in code.Where(x => x.Code == Newobj))
            {
                var ctor = proof.world.Resolve(method.M, MetadataTokens.EntityHandle(x.Operand));
                if (ctor.Def is not { } def || def.M != method.M || !IsCtor(def) ||
                    DeclaringType(def) != node || !ctor.Sig.ParameterTypes.IsEmpty) throw Bad(code.IndexOf(x));
                proof.RequireEmptyConstructor(def);
            }
        }

        void TreeSetCall(Path st, int at)
        {
            var key = st.Pop();
            var child = st.Pop();
            if (instance) st.Pop(receiver: true);
            if (example != null) SampleTreeCall(st, child, key, at);
            else if (booleanQuery)
            {
                // Read-only calls preserve both children, even if visited
                // twice. Reuse only the summary for the original probe.
                var part = st.Frame!.Summary(child) as TreePart;
                if (root == Nil || child != Nil && part == null)
                {
                    RequireStep(st, Cond.False, at, "recursive query must descend to a child");
                    return;
                }
                RequireStep(st, Eq(key, treeProbe), at, "recursive query key changed");
                var contains = part?.Contains ?? Cond.False;
                st.Stack.Add(S.FromCond(negateQuery ? S.Not(contains) : contains));
            }
            else if (keyOperation == KeyOperation.Add)
            {
                // Insertion can grow a subtree. A previous result need
                // not be smaller than the caller, even if it is live.
                const string invalid = "insertion must descend to an original child";
                if (root == Nil) RequireStep(st, Cond.False, at, invalid);
                else if (child == Nil)
                {
                    st.Frame = st.Frame!.Fresh(new TreeContents(Eq(treeProbe, key)), out var result);
                    st.Stack.Add(result);
                }
                else if (st.Frame!.Summary(child) is TreePart before)
                    ApplySummary(st, [child], new TreeContents(S.Or(before.Contains, Eq(treeProbe, key))), at, invalid);
                else RequireStep(st, Cond.False, at, invalid);
            }
            else
            {
                const string invalid = "tree update must descend to a live child or its result";
                if (child == Nil)
                    ApplySummary(st, [], null, at, invalid);
                else if (st.Frame!.Summary(child) is TreeContents before)
                {
                    var after = S.And(before.Contains, S.Not(Eq(treeProbe, key)));
                    ApplySummary(st, [child], new TreeContents(after), at, invalid, nullable: true);
                }
                else RequireStep(st, Cond.False, at, invalid);
            }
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
            if (x.Code == Newobj && keyOperation == KeyOperation.Add)
            {
                // The constructor was checked before any execution. The new
                // node has null children and a zero key until its initializer.
                Val fresh;
                if (example != null) fresh = SampleLeaf();
                else
                {
                    st.Frame = st.Frame!.Fresh(new FreshLeaf(), out fresh);
                    st.Keys = st.Keys!.Write(fresh, Smt.Const(0, 32));
                    st.Heap = st.Heap.Write(fresh, Nil);
                    st.Right = st.Right!.Write(fresh, Nil);
                }
                st.Stack.Add(fresh);
                return true;
            }
            if (SelfCall(x))
            {
                TreeSetCall(st, code.IndexOf(x));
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
            if (example == null && st.Frame!.Summary(id) is FreshLeaf)
            {
                if (value != null && x.Operand != keyField)
                    throw new Unsupported("only the key of a fresh tree leaf may be initialized");
            }
            else if (example == null && id != root)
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
                if (used.Add(id))
                {
                    var summary = st.Frame!.Summary(id);
                    if (summary is TreeContents tree) return tree.Contains;
                    if (summary is FreshLeaf) return Eq(probe, st.Keys!.Read(id));
                }
                Check(st.Guard, Cond.False, st.ReturnedAt, "shared, cyclic or stale subtree");
                return Cond.False;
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

        void CheckQueryResult(Path path, Cond expected, Val requested)
        {
            if (keyOperation != KeyOperation.Lookup)
            {
                CheckOrder([path], expected);
                return;
            }
            // The method cannot allocate or modify nodes. On a strictly
            // ordered tree the matching key identifies a unique input object.
            var id = path.Result!;
            if (id == Nil)
                Check(path.Guard, S.Not(expected), path.ReturnedAt, "missing tree key");
            else
            {
                if (example == null && id != root)
                    throw new Unsupported("return the current tree cursor on a hit");
                Check(path.Guard, S.And(expected, Eq(path.Keys!.Read(id), requested)),
                    path.ReturnedAt, "wrong tree node");
            }
        }

        // The loop may stop early or move to either child. Its compiled
        // branches must preserve membership of the same requested key.
        // Check the step on an arbitrary subtree, without entry-only facts.
        void CheckMembership(Path entry, Cond contains, bool negate)
        {
            Cond expected = negate ? S.Not(contains) : contains;
            foreach (var start in WalkEntry(entry.Copy(entry.Guard), TreeSetOp))
            {
                if (start.Result != null) CheckQueryResult(start, expected, treeProbe);
                else Check(start.Guard, S.And(Eq(start.Get(cursor), root), Eq(start.Get(Second), treeProbe)),
                    test, "tree query must start at the root with the requested key");
            }
            if (header < 0) return;
            entry.Slots = new() { [cursor] = root, [Second] = treeProbe };
            foreach (var step in WalkBlock(entry, test, TreeSetOp))
            {
                if (step.Result != null)
                {
                    CheckQueryResult(step, expected, treeProbe);
                    continue;
                }
                var next = step.Get(cursor);
                var child = step.Frame!.Summary(next) as TreePart;
                if (root == Nil || next != Nil && child == null)
                {
                    Check(step.Guard, Cond.False, test, "tree query must descend to a child");
                    continue;
                }
                Cond remaining = child?.Contains ?? Cond.False;
                Check(step.Guard, Eq(step.Get(Second), treeProbe), test, "query key changed");
                Check(step.Guard, Eq(S.FromCond(remaining), S.FromCond(contains)), test,
                    "descent changes key membership");
            }
        }

        public void VerifyTreeSet(string node, int other, int key, KeyOperation operation, bool negate, bool ordered)
        {
            paired = true;
            keyOperation = operation;
            rightLink = other;
            keyField = key;
            booleanQuery = operation is KeyOperation.Contains or KeyOperation.Lookup;
            if (operation == KeyOperation.Lookup && code.Any(SelfCall))
                throw new Unsupported("node-returning tree queries require an iterative descent");
            recursive = !booleanQuery || code.Any(SelfCall);
            if (booleanQuery)
            {
                negateQuery = negate;
                if (code.Any(x => x.Code == Stfld || x.Code is ILOpCode.Call or Callvirt && !SelfCall(x)))
                    throw new Unsupported("tree queries require read-only operations and direct recursion");
                ReadLoopCut();
                if (recursive && header >= 0) throw new Unsupported("combine a tree query with either a walk or recursion");
                if (header >= 0)
                {
                    cursor = Load(code[test]) ?? throw Bad(test);
                    if (cursor == Second) throw Bad(test);
                }
            }
            else
            {
                ReadDescent();
                if (operation == KeyOperation.Add) ValidateLeaves(node);
            }
            SampleTreeSets(negate, ordered);
            if (failed) return;
            example = null;

            var value = S.Fresh("root_key", 32);
            var requested = S.Fresh("requested_key", 32);
            var probe = treeProbe = booleanQuery ? requested : S.Fresh("probe_key", 32);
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
            // Without an ordering assumption either child can contain
            // the probe, regardless of its sibling and the root key.
            foreach (var shape in Unfold<TreePart>([l, r], ordered ? ValidChild : null))
            {
                root = shape.Root;
                var guard = shape.Guard;
                var before = root == Nil ? Cond.False : Eq(probe, value);
                foreach (var part in shape.Parts.Values) before = S.Or(before, part.Contains);
                var left = shape.Children[0];
                var right = shape.Children[1];
                var entry = new Path(guard, new(S, _ => left))
                {
                    Frame = shape.Open(),
                    Right = new(S, _ => right), Keys = new(S, _ => value),
                    Slots = new() { [Input] = root, [Second] = requested }
                };
                proof._bodyPaths.Add(guard);
                if (booleanQuery)
                {
                    CheckMembership(entry, before, negate);
                    continue;
                }
                var matches = Eq(probe, requested);
                var expected = operation == KeyOperation.Add ? S.Or(before, matches) : S.And(before, S.Not(matches));
                foreach (var path in UpdatePaths(entry)) CheckTreeSet(path, probe, expected);
            }
        }
    }
}
