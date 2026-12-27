using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        sealed record AggregatePart(Val Value) : HeapSummary;

        // A node predicate can inspect the two links for nullity or
        // identity. Both are concrete in each of the four presence cases.
        Cond MatchLinks(Val left, Val right, int other)
        {
            booleanQuery = true;
            var entry = new Path(Cond.True, new(S, _ => left)) { Slots = { [Input] = Id(1) } };
            bool Read(Path st, Instruction x)
            {
                if (x.Code != Ldfld) return false;
                if (st.Pop() != Id(1)) throw Bad(code.IndexOf(x));
                st.Stack.Add(x.Operand == link ? left : x.Operand == other ? right : throw Bad(code.IndexOf(x)));
                return true;
            }
            if (Run(entry, 0, code.Count, true, Read) is not [{ Result.K: 0 or 1 } result])
                throw new Unsupported("expected a predicate of the current node's links");
            return S.NonZero(result.Result!);
        }

        public void VerifyAggregate(TreeAggregate query, int other, int? key)
        {
            rightLink = other;
            booleanQuery = true;
            paired = query.Comparison != null;
            var predicate = query.Predicate is { } lambda
                ? new LinkProgram(proof, lambda, proof.NodeBody(lambda), link, true) : null;
            var op = query.Operation;
            static Val Word(int n) => Smt.Const(unchecked((uint)n), 32);
            var empty = op switch
            {
                Reduction.Count => Id(0),
                Reduction.All => Word(1),
                Reduction.Any => Word(0),
                _ => Word(query.Empty)
            };
            Val Extreme(Val a, Val b, bool min) => S.Ite(S.Compare(min ? "bvslt" : "bvsgt", a, b), a, b);

            // Fold the specification independently of the method's call
            // order. DefaultIfEmpty applies only to an entirely empty set.
            Val Expected(RootCase<AggregatePart> shape, Val value, Val probe)
            {
                if (shape.Root == Nil) return empty;
                if (op == Reduction.Height)
                {
                    var left = shape.Part(0)?.Value ?? empty;
                    var right = shape.Part(1)?.Value ?? empty;
                    return S.Binary("bvadd", Word(1), Extreme(left, right, false));
                }
                if (op is Reduction.Minimum or Reduction.Maximum)
                {
                    foreach (var child in shape.Parts.Values)
                        value = Extreme(value, child.Value, op == Reduction.Minimum);
                    return value;
                }
                Cond match = predicate != null ? predicate.MatchLinks(shape.Children[0], shape.Children[1], other)
                    : query.Comparison == "distinct" ? S.Not(Eq(value, probe)) : S.Compare(query.Comparison!, value, probe);
                if (op == Reduction.Count)
                {
                    // Even on a 64-bit target each distinct object owns
                    // two reference slots, so its tree's count fits Int64.
                    var count = S.Ite(match, Id(1), Id(0));
                    foreach (var child in shape.Parts.Values) count = S.Binary("bvadd", count, child.Value);
                    return count;
                }
                foreach (var child in shape.Parts.Values)
                    match = op == Reduction.All ? S.And(match, S.NonZero(child.Value)) : S.Or(match, S.NonZero(child.Value));
                return S.FromCond(match);
            }

            string Describe(Val v) => query.ResultType switch
            {
                "Boolean" => (v.K != 0).ToString(),
                "Int32" => unchecked((int)v.K!.Value).ToString(),
                _ => unchecked((long)v.K!.Value).ToString()
            };

            Val Step(RootCase<AggregatePart> shape, Val value, Val probe)
            {
                var expected = Expected(shape, value, probe);
                var entry = PairFrame(shape.Root, probe, new(S, _ => shape.Children[0]), shape.Guard);
                bool Evaluate(Path st, Instruction x)
                {
                    if (instance && x.Code == Ldarg_0) st.Stack.Add(Receiver);
                    else if (IntLiteral(x) is int literal) st.Stack.Add(Word(literal));
                    else if (x.Code == Ldfld)
                    {
                        var receiver = st.Pop();
                        if (receiver == Nil)
                        {
                            RequireStep(st, Cond.False, code.IndexOf(x), "dereferences null");
                            return true;
                        }
                        if (receiver != shape.Root) throw Bad(code.IndexOf(x));
                        st.Stack.Add(x.Operand == link ? shape.Children[0] : x.Operand == other ? shape.Children[1]
                            : x.Operand == key ? value : throw Bad(code.IndexOf(x)));
                    }
                    else if (SelfCall(x))
                    {
                        if (paired && st.Pop() != probe)
                            throw new Unsupported("a recursive tree aggregate changes the query argument");
                        var child = st.Pop();
                        if (instance) st.Pop(receiver: true);
                        else if (x.Code == Callvirt) throw Bad(code.IndexOf(x));
                        if (shape.Root == Nil || child != Nil && !shape.Parts.ContainsKey(child))
                            throw new Unsupported("a recursive tree aggregate must descend to a child");
                        st.Stack.Add(child == Nil ? empty : shape.Parts[child].Value);
                    }
                    else if (x.Code == ILOpCode.Call)
                    {
                        var callee = proof.world.Resolve(method.M, MetadataTokens.EntityHandle(x.Operand));
                        proof.RequireFrameworkMember(callee);
                        if (callee.Key is not ("System.Math::Max(Int32,Int32)Int32" or "System.Math::Min(Int32,Int32)Int32"))
                            throw Bad(code.IndexOf(x));
                        st.Stack.Add(Extreme(st.Pop(), st.Pop(), callee.Key == "System.Math::Min(Int32,Int32)Int32"));
                    }
                    else if (x.Code == Add && op == Reduction.Height)
                    {
                        var b = st.Pop();
                        var a = st.Pop();
                        if (a.Width != 32 || b.Width != 32) throw Bad(code.IndexOf(x));
                        var sum = S.Binary("bvadd", a, b);
                        var wide = S.Binary("bvadd", S.Resize(a, 64, true), S.Resize(b, 64, true));
                        Check(st.Guard, Eq(S.Resize(sum, 64, true), wide), code.IndexOf(x), "height arithmetic overflow");
                        st.Stack.Add(sum);
                    }
                    else if (x.Code == Conv_i8 && op == Reduction.Count) st.Stack.Add(S.Resize(st.Pop(), 64, true));
                    else if (x.Code == Add && op == Reduction.Count)
                    {
                        var b = st.Pop();
                        var a = st.Pop();
                        if (a.Width != 64 || b.Width != 64) throw Bad(code.IndexOf(x));
                        st.Stack.Add(S.Binary("bvadd", a, b));
                    }
                    else if (x.Code is Clt or Cgt)
                    {
                        var b = st.Pop();
                        var a = st.Pop();
                        st.Stack.Add(S.FromCond(S.Compare(x.Code == Clt ? "bvslt" : "bvsgt", a, b)));
                    }
                    else return false;
                    return true;
                }
                var paths = Run(entry, 0, code.Count, true, Evaluate);
                if (example != null && !failed && (paths is not [{ Guard.K: true, Result.K: not null }] || expected.K == null))
                    throw new Unsupported("inconclusive concrete tree evaluation");
                foreach (var path in paths)
                {
                    if (path.Result!.Width != expected.Width) throw Bad(path.ReturnedAt);
                    string reason = "wrong tree aggregate";
                    if (example != null && path.Result.K != expected.K)
                        reason += $" (expected {Describe(expected)}, returned {Describe(path.Result)})";
                    Check(path.Guard, Eq(path.Result, expected), path.ReturnedAt, reason);
                }
                return expected;
            }

            // Check subtrees first. A concrete parent uses a child answer
            // only after verifying it on that exact subtree and argument.
            var emptyChecked = new HashSet<int>();
            Val Sample(SampleTree? tree, int threshold)
            {
                // Step substitutes the identity for null children. Check the
                // base case at this argument before using that substitution.
                if (tree != null && emptyChecked.Add(paired ? threshold : 0))
                    Sample(null, threshold);
                if (failed) return empty;
                var parts = new Dictionary<Val, AggregatePart>();
                Val Child(SampleTree? t, ulong id)
                {
                    if (t == null || failed) return Nil;
                    parts.Add(Id(id), new(Sample(t, threshold)));
                    return Id(id);
                }
                var left = Child(tree?.Left, 2);
                var right = Child(tree?.Right, 3);
                if (failed) return empty;
                static string Show(SampleTree? t) => t == null ? "_" : $"{t.Value},{Show(t.Left)},{Show(t.Right)}";
                example = $"preorder [{Show(tree)}]" + (paired ? $", argument {threshold}" : "");
                return Step(new(tree == null ? Nil : Id(1), [left, right], parts, Cond.True),
                    Word(tree?.Value ?? 0), Word(threshold));
            }
            if (key != null)
            {
                Sample(new(0, null, new(-1)), 0);
                Sample(new(int.MinValue, new(int.MaxValue)), int.MinValue);
                Sample(new(int.MaxValue, new(int.MaxValue)), int.MaxValue);
            }
            int samples = op == Reduction.Height ? Math.Min(4, query.HeightLimit) : 4;
            for (int size = 1; size <= samples && !failed; size++)
                foreach (var tree in Shapes(-1, size)) Sample(tree, 0);
            if (failed) return;
            example = null;

            // Nonempty child answers are independent. This covers
            // unordered trees, duplicate keys and every finite depth.
            AggregatePart Unknown(string name) => new(query.ResultType == "Boolean"
                ? S.FromCond(S.FreshBool(name)) : S.Fresh(name, empty.Width));
            var value = S.Fresh("root_key", 32);
            var probe = S.Fresh("query_argument", 32);
            // A nonempty child is strictly shorter than its parent.
            // Both extremes are possible, independently on either side.
            Cond Valid(int _, AggregatePart child) => op == Reduction.Height
                ? S.And(Le(Word(1), child.Value), Lt(child.Value, Word(query.HeightLimit))) : Cond.True;
            foreach (var shape in Unfold<AggregatePart>([Unknown("left_answer"), Unknown("right_answer")], Valid))
            {
                proof._bodyPaths.Add(shape.Guard);
                Step(shape, value, probe);
            }
        }
    }
}
