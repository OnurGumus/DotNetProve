using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        const int Third = -3;
        sealed record TreeCell(Val Key, Val Left, Val Right);

        // A nonempty in-order sequence is summarized by its endpoints
        // and strictness. Null represents the empty sequence. Concatenation
        // is independent of the helper's bounds, tests and call order.
        sealed record Order(Val First, Val Last, Cond Strict) : HeapSummary;
        Order Join(Order? left, Val key, Order? right)
        {
            Cond strict = Cond.True;
            if (left != null) strict = S.And(left.Strict, S.Compare("bvslt", left.Last, key));
            if (right != null)
                strict = S.And(strict, S.And(right.Strict, S.Compare("bvslt", key, right.First)));
            return new(left?.First ?? key, right?.Last ?? key, strict);
        }

        // Candidate induction hypothesis for a Boolean helper taking
        // two signed bounds. Prove it for all bounds, even crossed ones.
        Cond Within(Order? order, Val low, Val high) => order == null ? Cond.True :
            S.And(order.Strict, S.And(S.Compare("bvslt", low, S.Resize(order.First, 64, true)),
                S.Compare("bvslt", S.Resize(order.Last, 64, true), high)));

        sealed class OrderCase(LinkProgram helper, bool hasThis)
        {
            public LinkProgram Helper => helper;
            public bool HasThis => hasThis;
            public readonly Dictionary<Val, TreeCell> Cells = [];
            public Dictionary<Val, Order>? Summaries;
            public readonly HashSet<(Val, Val, Val)> Active = [];
            public int Calls;
        }

        List<Path> OrderPaths(OrderCase tree, Val current, Cond guard, Val? low = null, Val? high = null)
        {
            var entry = new Path(guard, new(S, _ => Nil)) { Slots = new() { [Input] = current } };
            if (low != null)
            {
                entry.Slots[Second] = low;
                entry.Slots[Third] = high!;
            }
            bool Execute(Path st, Instruction x)
            {
                if (IntLiteral(x) is int n) st.Stack.Add(Smt.Const((uint)n, 32));
                else if (x.Code == Ldc_i8) st.Stack.Add(Smt.Const((ulong)x.RawOperand, 64));
                else if (x.Code is Conv_i8 or Conv_u8) st.Stack.Add(S.Resize(st.Pop(), 64, x.Code == Conv_i8));
                else if (x.Code is Clt or Cgt)
                {
                    var b = st.Pop();
                    var a = st.Pop();
                    if (a.Width != b.Width) throw Bad(code.IndexOf(x));
                    st.Stack.Add(S.FromCond(S.Compare(x.Code == Clt ? "bvslt" : "bvsgt", a, b)));
                }
                else if (x.Code == Ldfld)
                {
                    var node = st.Pop();
                    if (node == Nil)
                    {
                        Check(st.Guard, Cond.False, code.IndexOf(x), "dereferences null");
                        st.Guard = Cond.False;
                    }
                    else if (!tree.Cells.TryGetValue(node, out var cell))
                        throw new Unsupported("field access inside an abstract subtree");
                    else if (x.Operand == link) st.Stack.Add(cell.Left);
                    else if (x.Operand == rightLink) st.Stack.Add(cell.Right);
                    else if (x.Operand == keyField) st.Stack.Add(cell.Key);
                    else throw Bad(code.IndexOf(x));
                }
                else if (tree.Helper.SelfCall(x))
                {
                    var hi = st.Pop();
                    var lo = st.Pop();
                    var child = st.Pop();
                    if (tree.HasThis) st.Pop(receiver: true);
                    if (hi.Width != 64 || lo.Width != 64) throw Bad(code.IndexOf(x));
                    if (tree.Summaries != null)
                    {
                        // The wrapper can ask about the whole tree. Each
                        // inductive use inside the helper must descend.
                        if (low != null && (current == Nil || child != Nil &&
                            child != tree.Cells[current].Left && child != tree.Cells[current].Right))
                        {
                            Check(st.Guard, Cond.False, code.IndexOf(x), "recursive call must descend to a child");
                            st.Guard = Cond.False;
                        }
                        else
                        {
                            var order = child == Nil ? null : tree.Summaries[child];
                            st.Stack.Add(S.FromCond(Within(order, lo, hi)));
                        }
                    }
                    else if (!tree.Active.Add((child, lo, hi)))
                    {
                        Check(st.Guard, Cond.False, code.IndexOf(x), "repeats a recursive call without progress");
                        st.Guard = Cond.False;
                    }
                    else
                    {
                        // Limit only the concrete search for witnesses.
                        if (++tree.Calls <= 64 &&
                            tree.Helper.OrderPaths(tree, child, st.Guard, lo, hi) is [var end])
                            st.Stack.Add(end.Result!);
                        else st.Guard = Cond.False;
                        tree.Active.Remove((child, lo, hi));
                    }
                }
                else return false;
                return true;
            }
            return Run(entry, 0, code.Count, true, Execute);
        }

        void CheckOrder(List<Path> paths, Cond expected)
        {
            foreach (var path in paths)
            {
                if (path.Result is not { Width: 32 } result) throw Bad(path.ReturnedAt);
                string reason = "wrong tree predicate";
                if (example != null && expected.K is bool want && result.K is ulong actual)
                    reason += $" (expected {want}, returned {actual != 0})";
                Check(path.Guard, Eq(result, S.FromCond(expected)), path.ReturnedAt, reason);
            }
        }

        public void VerifyInOrder(string node, int other, int key, bool negate)
        {
            if (code.Where(x => x.Code is ILOpCode.Call or Callvirt).ToArray() is not [var call] ||
                proof.world.Resolve(method.M, MetadataTokens.EntityHandle(call.Operand)) is not
                    { Def: { } target, TypeArgs: [], MethodArgs: [], Sig.ReturnType: "Boolean",
                      Sig.ParameterTypes: [var arg, "Int64", "Int64"] } callee ||
                arg != node || target.M != method.M || DeclaringType(target) != DeclaringType(method))
                throw new Unsupported("expected a Boolean tree helper taking a node and two Int64 bounds");
            var helper = new LinkProgram(proof, target, proof.NodeBody(target), link, callee.HasThis);
            foreach (var program in new[] { this, helper })
            {
                program.treeQuery = program.booleanQuery = true;
                program.rightLink = other;
                program.keyField = key;
            }
            var tree = new OrderCase(helper, callee.HasThis);
            SampleOrders(tree, negate);
            if (failed || helper.failed) return;
            example = helper.example = null;

            var low = S.Fresh("tree_lower", 64);
            var high = S.Fresh("tree_upper", 64);
            var value = S.Fresh("tree_value", 32);
            Order Unknown(string name) => new(S.Fresh(name + "_first", 32),
                S.Fresh(name + "_last", 32), S.FreshBool(name + "_ordered"));
            var l = Unknown("left");
            var r = Unknown("right");
            foreach (var shape in Unfold<Order>([l, r], (_, order) =>
                S.Or(S.Not(order.Strict), Ordered(order.First, order.Last))))
            {
                tree.Cells.Clear();
                tree.Summaries = new(shape.Parts);
                var root = shape.Root;
                var guard = shape.Guard;
                Order? whole = null;
                if (root != Nil)
                {
                    tree.Cells[root] = new(value, shape.Children[0], shape.Children[1]);
                    whole = Join(shape.Part(0), value, shape.Part(1));
                    tree.Summaries[root] = whole;
                }
                proof._bodyPaths.Add(guard);
                helper.CheckOrder(helper.OrderPaths(tree, root, guard, low, high), Within(whole, low, high));
                var expected = whole?.Strict ?? Cond.True;
                CheckOrder(OrderPaths(tree, root, guard), negate ? S.Not(expected) : expected);
            }
        }

        sealed record SampleTree(int Value, SampleTree? Left = null, SampleTree? Right = null);
        void SampleOrders(OrderCase tree, bool negate)
        {
            void Test(SampleTree? root)
            {
                if (failed || tree.Helper.failed) return;
                tree.Cells.Clear();
                tree.Calls = 0;
                List<int> keys = [];
                List<string> shape = [];
                Val Visit(SampleTree? node)
                {
                    if (node == null)
                    {
                        shape.Add("_");
                        return Nil;
                    }
                    shape.Add(node.Value.ToString());
                    var id = Id((uint)shape.Count);
                    var left = Visit(node.Left);
                    keys.Add(node.Value);
                    var right = Visit(node.Right);
                    tree.Cells.Add(id, new(Smt.Const((uint)node.Value, 32), left, right));
                    return id;
                }
                var id = Visit(root);
                example = tree.Helper.example = $"preorder [{string.Join(",", shape)}]";
                bool ordered = keys.Zip(keys.Skip(1)).All(pair => pair.First < pair.Second);
                CheckOrder(OrderPaths(tree, id, Cond.True), ordered != negate ? Cond.True : Cond.False);
            }
            Test(null);
            foreach (int n in new[] { 0, int.MinValue, int.MaxValue }) Test(new(n));
            int[] values = [0, -1, 1];
            foreach (int a in values)
            foreach (int b in values)
            {
                Test(new(a, new(b)));
                Test(new(a, null, new(b)));
            }
            foreach (int a in values)
            foreach (int b in values)
            foreach (int c in values)
            {
                Test(new(a, new(b), new(c)));
                Test(new(a, new(b, null, new(c))));
                Test(new(a, null, new(b, new(c))));
            }
        }
    }
}
