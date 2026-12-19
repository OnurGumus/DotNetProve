using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        const int Fourth = -4;

        public void VerifyMove(string node, bool noOverflow, bool separate, bool legalOnly)
        {
            childEdit = ChildEdit.Move;
            checkChildOverflow = noOverflow;
            inPlaceEdit = recursive = paired = booleanQuery = true;
            var move = new ChildSequence(this, node, true, false, null);
            move.MoveSamples(separate, legalOnly);
            if (failed) return;
            foreach (var name in new[] { "source_slot", "dest_slot", "search_slot" })
                S.Defs.Append($"(declare-fun {name} ((_ BitVec 32)) Bool)\n");
            move.ProveMove(false, separate, legalOnly);
            if (!separate) move.ProveMove(true, false, legalOnly);
        }

        sealed partial class ChildSequence
        {
            string scope = "";
            Cond Flag(string name) => S.FreshBool(scope + name);
            Val Index(string name) => S.Fresh(scope + name, 32);
            static Val OtherCollection => Id(ulong.MaxValue - 1);
            Val destination = Nil, insertion = Zero;
            ChildView sourceBefore = null!, destBefore = null!;
            Cond unsafeMove = Cond.False;

            // Both parents are handles into one forest. For distinct handles,
            // at most one can occur below the other, in exactly one slot's
            // subtree. A direct edge also changes observable reference equality.
            ChildView ForestList(string name, Val owner, ulong offset, Val other,
                Cond below, Val anchor, out Cond domain)
            {
                var size = Index(name + "_count");
                var direct = S.And(below, Flag(name + "_direct"));
                Val Read(Val i) => S.Ite(S.Name($"({name}_slot {i.Smt})"),
                    S.Ite(S.And(direct, Equal(i, anchor)), other, Plus(Id(offset), S.Resize(i, 64, false))), Nil);
                domain = S.And(program.Le(size, Number(int.MaxValue)),
                    S.Or(S.NonZero(owner), Equal(size, Zero)));
                domain = S.And(domain, S.Or(S.Not(below), S.And(S.NonZero(other),
                    S.And(Less(anchor, size), S.NonZero(Read(anchor))))));
                return new(size, Read);
            }

            bool MoveStep(Path st, Instruction x)
            {
                int at = program.ChildCode.IndexOf(x);
                if (x.Code == Ldfld && x.Operand == program.ChildField)
                {
                    var owner = st.Pop();
                    if (owner != parent && owner != destination && owner != Nil) throw program.Bad(at);
                    Require(st, S.NonZero(owner), at, "null child collection receiver");
                    st.Stack.Add(owner == parent ? Collection : OtherCollection);
                    return true;
                }
                if (x.Code is not (ILOpCode.Call or Callvirt)) return Execute(st, x);
                if (x.Code == ILOpCode.Call && program.SearchMethod(x, node) is { } search)
                {
                    Search(st, search, at);
                    return true;
                }

                // Route each call by the list identity on the evaluation stack.
                // A saved local therefore sees subsequent edits through aliases.
                var member = program.ChildMember(x);
                int slot = st.Stack.Count - member.Sig.ParameterTypes.Length - 1;
                if (slot < 0 || st.Stack[slot] != OtherCollection) return Execute(st, x);
                st.Stack[slot] = Collection;
                (st.View, st.OtherView) = (st.OtherView, st.View);
                bool handled = Execute(st, x);
                (st.View, st.OtherView) = (st.OtherView, st.View);
                return handled;
            }

            List<Path> MovePaths(Cond domain)
            {
                var start = new Path(domain, new(S, _ => Nil))
                {
                    Slots = new() { [Input] = parent, [Second] = position, [Third] = destination, [Fourth] = insertion },
                    View = sourceBefore, OtherView = destBefore
                };
                return program.Run(start, 0, program.ChildCode.Count, true, MoveStep);
            }

            public void ProveMove(bool same, bool separate, bool legalOnly)
            {
                scope = same ? "same_" : "distinct_";
                sampleHeap = null;
                parent = S.Ite(Flag("has_source"), Id(1), Nil);
                destination = same ? parent : S.Ite(Flag("has_destination"), Id(2), Nil);
                position = Index("from_index");
                insertion = Index("to_index");
                probe = Index("original_slot");
                var down = same || separate ? Cond.False : Flag("destination_below");
                var up = same || separate ? Cond.False : Flag("source_below");
                var anchor = Index("branch");
                sourceBefore = ForestList("source", parent, 3, destination, down, anchor, out var domain);
                destBefore = sourceBefore;
                if (!same)
                {
                    destBefore = ForestList("dest", destination, 1UL << 32, parent, up, anchor, out var destDomain);
                    domain = S.And(domain, S.And(destDomain, S.Not(S.And(up, down))));
                }
                unsafeMove = S.And(down, Equal(position, anchor));
                var n = sourceBefore.Length;
                var m = destBefore.Length;
                var valid = S.And(S.And(S.NonZero(parent), S.NonZero(destination)),
                    S.And(Less(position, n), S.And(S.Not(unsafeMove),
                        same ? Less(insertion, n) : program.Le(insertion, m))));
                if (legalOnly) domain = S.And(domain, valid);
                // As for insertion, successful growth is required only where
                // the postcondition actually grows the destination list.
                if (!same) domain = S.And(domain, S.Or(S.Not(valid), Less(m, Number(int.MaxValue))));
                program.RecordShape(domain);
                foreach (var end in MovePaths(domain))
                {
                    var source = end.View!;
                    var dest = same ? source : end.OtherView!;
                    void Check(Cond guard, Cond holds, string reason) =>
                        program.Check(S.And(end.Guard, guard), holds, end.ReturnedAt, reason);

                    // Check the forward image of every input slot, independent
                    // of how the implementation produced its output lists.
                    Check(Cond.True, Equal(source.Length, same ? n : S.Ite(valid, Minus(n, One), n)), "wrong source count");
                    Check(valid, Equal(dest.Read(insertion), sourceBefore.Read(position)), "wrong moved subtree");
                    Val ShiftRight(Val i) => S.Ite(S.And(valid, program.Le(insertion, i)), Plus(i, One), i);
                    var retained = S.And(Less(probe, n), S.Not(S.And(valid, Equal(probe, position))));
                    var shifted = S.Ite(S.And(valid, Less(position, probe)), Minus(probe, One), probe);
                    Check(retained, Equal(source.Read(same ? ShiftRight(shifted) : shifted), sourceBefore.Read(probe)),
                        "wrong source identity or order");
                    if (same) continue;
                    Check(Cond.True, Equal(dest.Length, S.Ite(valid, Plus(m, One), m)), "wrong destination count");
                    Check(Less(probe, m), Equal(dest.Read(ShiftRight(probe)), destBefore.Read(probe)),
                        "wrong destination identity or order");
                }
            }

            Dictionary<Val, Val[]>? sampleHeap;
            static ChildView SampleList(Val[] slots) =>
                new(Number(slots.Length), i => i.K < (uint)slots.Length ? slots[(int)i.K.Value] : Nil);

            public void MoveSamples(bool separate, bool legalOnly)
            {
                // Include a grandchild so a guard which tests only the
                // immediate child cannot pass as a cycle check.
                foreach (string shape in new[] { "distinct", "same", "direct", "nested", "ancestor", "empty", "sparse", "null source", "null destination" })
                {
                    if (separate && shape is "same" or "direct" or "nested" or "ancestor") continue;
                    parent = shape == "null source" ? Nil : Id(1);
                    destination = shape == "null destination" ? Nil : shape == "same" ? parent : Id(2);
                    Val[] a = parent == Nil ? [] : [shape == "direct" ? destination : shape == "sparse" ? Nil : Id(3), Id(4), Id(5)];
                    Val[] b = destination == Nil || shape == "empty" ? [] : parent == destination ? a :
                        [shape == "ancestor" ? parent : Id(6), Id(7)];
                    sampleHeap = new() { [Id(1)] = a, [Id(2)] = b, [Id(3)] = [shape == "nested" ? destination : Id(8)] };
                    sourceBefore = SampleList(a);
                    destBefore = SampleList(b);
                    for (int i = -1; i <= a.Length; i++)
                    for (int j = -1; j <= b.Length + 1; j++)
                    {
                        if (program.failed) return;
                        bool cycle = i == 0 && shape is "direct" or "nested";
                        bool valid = destination != Nil && (uint)i < a.Length && !cycle &&
                            (uint)j <= b.Length - (parent == destination ? 1 : 0);
                        if (legalOnly && !valid) continue;
                        var left = a.ToList();
                        var right = parent == destination ? left : b.ToList();
                        if (valid)
                        {
                            left.RemoveAt(i);
                            right.Insert(j, a[i]);
                        }
                        position = Number(i);
                        insertion = Number(j);
                        program.example = $"{shape} parents, counts {a.Length} and {b.Length}, move {i} to {j}";
                        foreach (var end in MovePaths(Cond.True))
                        {
                            bool Matches(ChildView view, List<Val> expected) =>
                                view.Length.K == (uint)expected.Count &&
                                expected.Select((v, k) => view.Read(Number(k)) == v).All(match => match);
                            if (Matches(end.View!, left) && (parent == destination || Matches(end.OtherView!, right))) continue;
                            string reason = cycle ? "unsafe move into a descendant changed the forest" :
                                !valid ? "invalid move changed the forest" :
                                end.View!.Length.K > (uint)left.Count ? "extra child in source" :
                                parent != destination && end.OtherView!.Read(insertion) != a[i] ? "wrong moved subtree" :
                                "wrong child ownership or order";
                            program.Check(end.Guard, Cond.False, end.ReturnedAt, reason);
                        }
                    }
                }
                program.example = null;
            }
        }
    }
}
