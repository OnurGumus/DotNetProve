sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // A completed subtree can either return a node or leave a scalar
        // entry for its parent. Track whether the implementation and First
        // selected the same identity, even when only one stopped early.
        enum Hit { None, Left, Right, Here }
        sealed record Subtree(bool Exists, int Members, int Here, int? Stored, bool Match, bool Agree);
        sealed record Representative(int Size, SampleTree? Tree);

        public void VerifyPostorder(PostorderSearch spec, int other, string node)
        {
            if (proof.nativeWidth == 16) throw new Unsupported("postorder storage requires 32 or 64 bits");
            treeQuery = booleanQuery = true;
            rightLink = other;
            var reference = new LinkProgram(proof, spec.Reference, proof.NodeBody(spec.Reference), link, false);
            var matches = reference.MembershipPredicate(node);
            var loop = ReadPostLoop(node);
            var states = new Dictionary<Subtree, Representative>
            {
                [new(false, 0, 0, 0, false, true)] = new(0, null)
            };
            bool changed = true;
            bool reached = false;
            while (changed)
            {
                changed = false;
                var children = states.ToArray();
                foreach (var (left, a) in children)
                foreach (var (right, b) in children)
                foreach (int here in new[] { 0, 1, 2 })
                {
                    int size = 1 + a.Size + b.Size;
                    if (size > spec.Limit || (left.Members & right.Members) != 0 ||
                        ((left.Members | right.Members) & here) != 0) continue;
                    var step = new PostStep(left.Exists ? Id(2) : Nil, right.Exists ? Id(3) : Nil,
                        Target(1), Target(2), left.Stored ?? 0, right.Stored ?? 0);
                    Val Target(int bit) => here == bit ? Id(1) : left.Here == bit ? Id(2) :
                        right.Here == bit ? Id(3) : Id((uint)bit + 3);

                    // The first pop must schedule both present children
                    // followed by this node. A child can stop the entire
                    // search before the other child or the parent finishes.
                    var visit = PostEvent(loop, step, false);
                    var frames = visit.Pending.Select(Parts).ToArray();
                    var pending = new[] { step.Left, step.Right }.Where(id => id != Nil).ToArray();
                    if (visit.Result != null || visit.Cut != null || frames.Length != pending.Length + 1 ||
                        frames[^1] is not [var current, { K: 1 }] || current != Id(1) ||
                        frames.SkipLast(1).Any(item => item is not [_, { K: 0 }]))
                        throw new Unsupported("expected a finish frame after the child visits");
                    var order = frames.SkipLast(1).Select(item => item[0]).ToArray();
                    bool reverse = !order.SequenceEqual(pending);
                    if (reverse && !order.SequenceEqual(pending.Reverse()))
                        throw new Unsupported("expected exactly one visit per present child");

                    int members = left.Members | right.Members | here;
                    var expected = left.Match ? Hit.Left : right.Match ? Hit.Right :
                        matches[members] ? Hit.Here : Hit.None;
                    var actual = left.Stored == null && (!reverse || right.Stored != null) ? Hit.Left :
                        right.Stored == null ? Hit.Right : Hit.None;
                    int? stored = null;
                    if (actual == Hit.None)
                    {
                        var finish = PostEvent(loop, step, true);
                        if (!finish.Pending.IsEmpty) throw Bad(loop.Start);
                        if (finish.Result == Id(1)) actual = Hit.Here;
                        else if (finish.Result == null && finish.Cut?.K is ulong value) stored = (int)value;
                        else throw new Unsupported("expected a stored child result or the current node");
                    }
                    bool agree = actual == expected && (actual == Hit.Left ? left.Agree : actual != Hit.Right || right.Agree);
                    var result = new Subtree(true, members, here, stored, expected != Hit.None, agree);
                    if (states.TryGetValue(result, out var old) && old.Size <= size) continue;
                    var tree = new SampleTree(here, a.Tree, b.Tree);
                    if (members == 3)
                    {
                        reached = true;
                        if (expected == Hit.None) throw new Unsupported("the postorder predicate can have no match");
                        if (!agree)
                        {
                            static string Show(SampleTree? t) => t == null ? "_" :
                                $"{(t.Value == 1 ? "p" : t.Value == 2 ? "q" : "x")},{Show(t.Left)},{Show(t.Right)}";
                            example = size <= 64 ? $"preorder [{Show(tree)}]" : $"tree with {size} nodes";
                            proof._bodyPaths.Add(Cond.True);
                            Check(Cond.True, Cond.False, loop.Start, actual == Hit.None ?
                                "search exhausted before returning a match" : "wrong first matching node");
                            return;
                        }
                    }
                    // Retain the smallest witness for each observable state.
                    // Larger representatives add no new parent transitions.
                    states[result] = new(size, tree);
                    if (states.Count > 64) throw new Unsupported("postorder state space did not stabilize");
                    changed = true;
                }
            }
            if (!reached) throw new Unsupported("no tree contains both targets within the size bound");
            proof._bodyPaths.Add(Cond.True);
        }
    }
}
