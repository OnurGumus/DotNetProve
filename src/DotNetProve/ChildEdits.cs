sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        ChildEdit childEdit;
        bool requirePosition, inPlaceEdit, covariantChildren;

        // Views are immutable. Each write creates a new index map for
        // this path. All references to the collection see the new map.
        sealed record ChildView(Val Length, Func<Val, Val> Read);

        sealed partial class ChildSequence
        {
            ChildEdit Edit => program.childEdit;
            bool Editing => Edit != ChildEdit.None;
            bool HasSubtree => Edit is ChildEdit.Insert or ChildEdit.Replace;
            Val position = Zero, incoming = Nil;
            Val Size(Path st) => st.View?.Length ?? count;
            Cond ValidPosition() => S.And(S.NonZero(parent),
                Edit == ChildEdit.Insert ? program.Le(position, count) : Less(position, count));

            public void PrepareEdit()
            {
                if (!Editing) return;
                position = S.Fresh("edit_index", 32);
                // A separate input cannot be a descendant, the parent,
                // or the collection itself. Its interior is never exposed.
                if (HasSubtree) incoming = S.Ite(S.FreshBool("has_child"), Id(1UL << 40), Nil);
            }

            void Reverse(Path st)
            {
                if (st.View is { } old)
                    st.View = new(old.Length, i => old.Read(Minus(Minus(old.Length, One), i)));
                else st.ReverseSlots = !st.ReverseSlots;
            }

            void Replace(Path st, Val index, Val prior, Val value, int at)
            {
                // An assignment of the recursive result back to the
                // visited slot must preserve that slot across the loop cut.
                if (replay == null && Edit == ChildEdit.RemoveEverywhere &&
                    program.header >= 0 && at >= program.header && at < program.test)
                {
                    Require(st, Equal(prior, value), at, "recursive store must preserve the visited child");
                    return;
                }
                if (replay == null && program.covariantChildren)
                    Require(st, S.Or(Equal(prior, value), Equal(value, Nil)), at,
                        "array element type may reject a different child");
                var old = st.View!;
                st.View = new(old.Length, i => S.Ite(Equal(i, index), value, old.Read(i)));
            }

            // Model the actual operations independently of the requested
            // postcondition. A null Val reference denotes removal, whereas
            // the node identity Nil is an ordinary inserted null slot.
            void Splice(Path st, Val index, Val? value, int at)
            {
                var old = st.View!;
                if (value == null)
                {
                    Require(st, Less(index, old.Length), at, "removal index outside collection");
                    st.View = new(Minus(old.Length, One), i =>
                        old.Read(S.Ite(Less(i, index), i, Plus(i, One))));
                }
                else
                {
                    Require(st, program.Le(index, old.Length), at, "insertion index outside collection");
                    Require(st, Less(old.Length, Number(int.MaxValue)), at, "child count cannot grow");
                    st.View = new(Plus(old.Length, One), i => S.Ite(Equal(i, index), value,
                        old.Read(S.Ite(Less(i, index), i, Minus(i, One)))));
                }
            }

            // Track the original child at an arbitrary index. A recursive
            // deletion may visit it before or after deleting its sibling.
            Cond Retained() => S.And(Less(probe, count),
                S.And(S.NonZero(original(probe)), S.Not(Equal(probe, position))));

            Cond Visited(Val limit, Val steps, bool descending)
            {
                var shifted = S.And(Less(limit, count), Less(position, probe));
                var index = S.Ite(shifted, Minus(probe, One), probe);
                var ordinal = descending ? Minus(Minus(limit, One), index) : index;
                return S.And(Retained(), Less(ordinal, steps));
            }

            void CheckEdit(Path end)
            {
                var after = end.View!;
                var valid = ValidPosition();
                var length = Edit switch
                {
                    ChildEdit.Insert => Plus(count, One),
                    ChildEdit.Replace => count,
                    _ => Minus(count, One)
                };
                void Check(Cond guard, Cond holds, string reason) =>
                    program.Check(S.And(end.Guard, guard), holds, end.ReturnedAt, reason);

                Check(Cond.True, Equal(after.Length, S.Ite(valid, length, count)), "wrong child count");
                if (HasSubtree)
                    Check(valid, Equal(after.Read(position), incoming), "wrong incoming subtree");

                // Forward image of every retained input slot. Together
                // with the length and the inserted slot this determines
                // every output identity, including nulls, in order.
                var retained = Less(probe, count);
                Val destination;
                if (Edit == ChildEdit.Insert)
                    destination = S.Ite(S.And(valid, program.Le(position, probe)), Plus(probe, One), probe);
                else
                {
                    retained = S.And(retained, S.Not(Equal(probe, position)));
                    destination = Edit == ChildEdit.Replace ? probe :
                        S.Ite(S.And(valid, Less(position, probe)), Minus(probe, One), probe);
                }
                Check(retained, Equal(after.Read(destination), original(probe)), "wrong retained child identity or order");
                if (Edit == ChildEdit.RemoveEverywhere)
                    Check(Cond.True, Same(end.ProbeFlipped, Retained()), "missed a retained child subtree");
            }

            // Concrete replay uses independent List operations for the
            // expected image and interprets the implementation's IL.
            void EditSamples()
            {
                void Test(int size, int index, bool present, bool sparse)
                {
                    var root = size < 0 ? Nil : Id(1);
                    var heap = new Dictionary<Val, Val[]>();
                    Val Make(int n, int depth)
                    {
                        var id = Id((uint)heap.Count + 1);
                        var slots = new Val[n];
                        heap.Add(id, slots);
                        for (int i = 0; i < n; i++)
                            slots[i] = depth == 0 && sparse && i == 0 ? Nil : Make(depth == 0 ? 2 : 0, depth + 1);
                        return id;
                    }
                    if (size >= 0) Make(size, 0);
                    var added = present ? Make(1, 1) : Nil;
                    var expected = new Dictionary<Val, List<Val>>();
                    void Expect(Val id)
                    {
                        if (id == Nil) return;
                        var slots = heap[id].ToList();
                        if (Edit == ChildEdit.Insert && (uint)index <= slots.Count) slots.Insert(index, added);
                        else if ((uint)index < slots.Count)
                        {
                            if (Edit == ChildEdit.Replace) slots[index] = added;
                            else slots.RemoveAt(index);
                        }
                        expected[id] = slots;
                        if (Edit == ChildEdit.RemoveEverywhere)
                            foreach (var child in slots) Expect(child);
                    }
                    Expect(root);
                    program.example = (size < 0 ? "null tree" : $"root child count {size}") + $", index {index}" +
                        (size > 0 ? ", each child has two leaves" : "") + (sparse ? ", slot 0 is null" : "") +
                        (HasSubtree ? present ? ", separate child" : ", null child" : "");
                    int calls = 0;
                    Val? Visit(Val current)
                    {
                        if (++calls > 128) return null;
                        var slots = current == Nil ? [] : heap[current];
                        var level = new ChildSequence(program, node, list, mirror, enumerator)
                        {
                            parent = current, count = Number(slots.Length), position = Number(index), incoming = added,
                            original = i => i.K < (uint)slots.Length ? slots[(int)i.K.Value] : Nil, replay = Visit
                        };
                        var paths = program.WalkEntry(level.Start(Cond.True), level.Execute);
                        for (int k = 0; k <= slots.Length + 2 && paths is [var path]; k++)
                        {
                            if (path.Result != null)
                            {
                                var view = path.View!;
                                if (current != Nil)
                                    heap[current] = Enumerable.Range(0, (int)view.Length.K!.Value)
                                        .Select(i => view.Read(Number(i))).ToArray();
                                return path.Result;
                            }
                            paths = program.WalkBlock(path, program.test, level.Execute);
                        }
                        return null;
                    }
                    if (Visit(root) is not { } result) return;
                    int end = program.ChildCode.Count - 1;
                    program.Check(Cond.True, Equal(result, root), end, "wrong tree root");
                    foreach (var (id, slots) in expected)
                    {
                        var actual = heap[id];
                        if (actual.SequenceEqual(slots)) continue;
                        var nodes = actual.Where(x => x != Nil).ToArray();
                        string issue = nodes.Contains(id) ? "cycle through the parent" :
                            nodes.Distinct().Count() != nodes.Length ? "repeated child identity" :
                            id != root ? "wrong retained subtree" :
                            actual.Length != slots.Count ? "wrong child count" : "wrong child identity or order";
                        program.Check(Cond.True, Cond.False, end, issue);
                    }
                }

                for (int n = -1; n <= 4 && !program.failed; n++)
                for (int i = -1; i <= n + 1; i++)
                {
                    if (program.requirePosition && (n < 0 || i < 0 || i >= n && !(Edit == ChildEdit.Insert && i == n))) continue;
                    Test(n, i, HasSubtree, false);
                    if (program.failed) break;
                    if (HasSubtree) Test(n, i, false, false);
                    if (n > 1 && !program.failed) Test(n, i, HasSubtree, true);
                    if (program.failed) break;
                }
                // A literal in a guard can identify a boundary outside
                // the short examples. Limit only the search for witnesses.
                if (Edit != ChildEdit.RemoveEverywhere)
                    foreach (int i in program.ChildCode.Select(IntLiteral).OfType<int>()
                        .Where(i => i is >= 4 and < 4096).Distinct().Take(8))
                    {
                        if (program.failed) break;
                        Test(i + 1, i, HasSubtree, false);
                    }
                program.example = null;
            }
        }
    }
}
