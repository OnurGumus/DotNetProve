using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        int ChildToken => MetadataTokens.GetRowNumber(method.H);
        readonly Dictionary<MethodRef, ChildSequence> searches = [];
        // A call's signature proposes a reachability summary. Its own
        // implementation must establish the summary before it can be used.
        ChildSequence? SearchMethod(Instruction x, string node)
        {
            var call = proof.world.Resolve(method.M, MetadataTokens.EntityHandle(x.Operand));
            if (call is not { HasThis: false, Def: { } helper, TypeArgs: [], MethodArgs: [] } ||
                call.Sig.ReturnType != "Boolean" || call.Sig.ParameterTypes is not [var a, var b] ||
                a != node || b != node || helper.M != method.M || DeclaringType(helper) != DeclaringType(method))
                return null;
            if (searches.TryGetValue(helper, out var found)) return found;
            var body = new LinkProgram(proof, helper, proof.NodeBody(helper), link, false)
            {
                paired = true, recursive = true, booleanQuery = true, checkChildOverflow = checkChildOverflow
            };
            body.ReadLoopCut();
            if (body.header >= 0 && (body.header == 0 || body.test <= body.header))
                throw new Unsupported("expected a child search with an entry test");
            return searches[helper] = new ChildSequence(body, node, true, false, null);
        }

        sealed partial class ChildSequence
        {
            LinkProgram Interpreter => program;
            bool checkedSearch;
            Val needle = Nil, branch = Zero;
            Cond below = Cond.False, direct = Cond.False;

            void Search(Path st, ChildSequence search, int at)
            {
                if (st.View != sourceBefore || st.OtherView != destBefore)
                    throw new Unsupported("check subtree membership before editing the forest");
                var target = st.Pop();
                var root = st.Pop();
                if (sampleHeap != null)
                {
                    search.Interpreter.example = program.example;
                    int budget = 128;
                    if (search.Visit(sampleHeap, root, target, ref budget) is { } result) st.Stack.Add(result);
                    else st.Guard = Cond.False;
                    program.failed |= search.Interpreter.failed;
                    return;
                }
                Require(st, S.And(S.NonZero(destination), Equal(target, destination)), at, "expected destination as search target");
                Require(st, S.And(Less(position, sourceBefore.Length), Equal(root, sourceBefore.Read(position))),
                    at, "expected the selected child as search root");
                if (!search.checkedSearch)
                {
                    search.ProveSearch(true);
                    search.ProveSearch(false);
                    search.checkedSearch = true;
                }
                st.Stack.Add(S.FromCond(unsafeMove));
            }

            // Only read-only calls on the child list are allowed here.
            // Apart from the two arguments and null, all node references
            // therefore originate in a checked slot of the current root.
            bool SearchStep(Path st, Instruction x)
            {
                int at = program.ChildCode.IndexOf(x);
                if (program.SelfCall(x))
                {
                    var target = st.Pop();
                    var child = st.Pop();
                    if (visitChild != null)
                    {
                        if (visitChild(child, target) is { } result) st.Stack.Add(result);
                        else st.Guard = Cond.False;
                        return true;
                    }
                    Require(st, Equal(target, needle), at, "recursive search changed target");
                    Require(st, S.And(S.NonZero(parent), S.And(S.Not(Equal(child, parent)),
                        S.Or(S.Not(Equal(child, needle)), direct))), at, "search must descend to a strict child");
                    st.Stack.Add(S.FromCond(S.And(below, Equal(child, original(branch)))));
                    return true;
                }
                if (x.Code is ILOpCode.Call or Callvirt &&
                    program.ChildMember(x).Key is not (ChildList + "::get_Count()Int32" or ChildList + "::get_Item(Int32)!0"))
                    throw new Unsupported("subtree searches must be read-only");
                return Execute(st, x);
            }

            Func<Val, Val, Val?>? visitChild;
            Val? Visit(Dictionary<Val, Val[]> heap, Val root, Val target, ref int budget)
            {
                if (--budget < 0) return null;
                int remaining = budget;
                var listView = SampleList(heap.GetValueOrDefault(root) ?? []);
                var level = new ChildSequence(program, node, true, false, null)
                {
                    parent = root, count = listView.Length, original = listView.Read,
                    visitChild = (child, sought) => Visit(heap, child, sought, ref remaining)
                };
                var start = level.Start(Cond.True);
                start.Slots[Second] = target;
                // On a bad recursive call, abandon this sample. Only the
                // induction can establish descent for every possible tree.
                var paths = program.WalkEntry(start, level.SearchStep);
                for (int k = 0; k <= (int)level.count.K!.Value + 1 && paths is [var path]; k++)
                {
                    if (path.Result != null)
                    {
                        budget = remaining;
                        return program.failed ? null : path.Result;
                    }
                    paths = program.WalkBlock(path, program.test, level.SearchStep);
                }
                return null;
            }

            void ProveSearch(bool empty)
            {
                scope = $"search_{program.ChildToken}_{(empty ? "empty" : "node")}_";
                program.example = null;
                parent = empty ? Nil : Id(1);
                var atRoot = empty ? Cond.False : Flag("at_root");
                needle = S.Ite(atRoot, parent, Id(2));
                below = empty ? Cond.False : S.And(S.Not(atRoot), Flag("in_branch"));
                direct = S.And(below, Flag("immediate"));
                branch = Index("target_branch");
                count = empty ? Zero : Index("arity");
                original = i => S.Ite(S.Name($"(search_slot {i.Smt})"),
                    S.Ite(S.And(direct, Equal(i, branch)), needle, Plus(Id(3), S.Resize(i, 64, false))), Nil);
                var domain = S.And(program.Le(count, Number(int.MaxValue)), S.Or(S.Not(below),
                    S.And(Less(branch, count), S.NonZero(original(branch)))));
                var start = Start(domain);
                start.Slots[Second] = needle;
                void Finish(Path path) => program.Check(path.Guard,
                    Equal(path.Result!, S.FromCond(S.Or(atRoot, below))), path.ReturnedAt, "incorrect subtree search");

                foreach (var entry in program.WalkEntry(start, SearchStep))
                {
                    if (entry.Result != null) { Finish(entry); continue; }
                    int test = program.test;
                    var written = program.ChildCode[program.header..(program.condition + 1)]
                        .Where(x => x.StoresLocal).Select(x => x.Local).ToHashSet();
                    if (written.Where(i => entry.Slots.TryGetValue(i, out var v) && v.Width == 32).ToArray()
                        is not [var counter]) throw new Unsupported("expected one child search index");
                    // At the loop test the target has not occurred at this
                    // root or in any completed child subtree.
                    Cond Absent(Val k) => S.Not(S.Or(atRoot, S.And(below, Less(branch, k))));
                    program.Check(entry.Guard, S.And(Equal(entry.Get(counter), Zero), Absent(Zero)), test,
                        "invalid initial search prefix");
                    var k = Index("searched");
                    var head = entry.Copy(S.And(entry.Guard, S.And(program.Le(k, count), Absent(k))));
                    foreach (int local in written) head.Slots.Remove(local);
                    head.Slots[counter] = k;
                    foreach (var step in program.WalkBlock(head, test, SearchStep))
                    {
                        if (step.Result != null) { Finish(step); continue; }
                        var next = Plus(k, One);
                        program.Check(step.Guard, S.And(Less(k, count),
                            S.And(Equal(step.Get(counter), next), Absent(next))), test, "search skipped a possible match");
                    }
                }
            }
        }
    }
}
