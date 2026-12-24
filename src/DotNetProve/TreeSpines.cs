using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // Preorder of a nonempty tree is root, preorder(left), preorder(right).
        // Attaching a disjoint tree at the last null right link appends its
        // preorder: at every node the right subtree is visited last.
        public void VerifyTraversal(int other)
        {
            rightLink = other;
            int outer = code.Count - 3;
            if (outer <= 1 || code[0].Code is not (Br or Br_s) || code[0].Target != code[outer].Pc ||
                Load(code[outer]) != Input || code[^2].Code is not (Brtrue or Brtrue_s) ||
                code[^2].Target != code[1].Pc || code[^1].Code != Ret)
                throw new Unsupported("expected a traversal until the current node is null");

            // A second loop can find a free child link. Validate the guard,
            // every cursor assignment and all entries before summarizing it.
            var inner = code.Take(outer).Where(x => x.Code.IsBranch() && x.Target <= x.Pc).ToArray();
            if (inner is not [var back]) throw Bad(0);
            header = code.FindIndex(x => x.Pc == back.Target);
            if (header <= 1) throw Bad(0);
            condition = code.IndexOf(back);
            test = code.FindIndex(x => x.Pc == code[header - 1].Target);
            ValidateDescent();
            if (followLeft || exit > outer) throw Bad(test);

            List<Path> Step(Path st, Val left, Val last)
            {
                void Follow(Path path)
                {
                    if (example != null) { Descend(path); return; }
                    if (path.Written || left == Nil || path.Get(cursor) != left)
                    {
                        RequireStep(path, Cond.False, jump, "expected descent from the unchanged first child");
                        return;
                    }
                    path.Slots[cursor] = last;
                }
                bool Access(Path path, Instruction x)
                {
                    if (x.Code is not (Ldfld or Stfld)) return false;
                    var value = x.Code == Stfld ? path.Pop() : null;
                    var id = path.Pop();
                    if (id == Nil)
                    {
                        RequireStep(path, Cond.False, code.IndexOf(x), "dereferences null");
                        return true;
                    }
                    // The only exposed locations are the current root's
                    // fields and the last right link. The rest stay framed.
                    if (example == null && id != root && (id != last || x.Operand != other))
                        throw new Unsupported("field access inside a folded traversal subtree");
                    var field = x.Operand == link ? path.Heap : x.Operand == other ? path.Right! : throw Bad(code.IndexOf(x));
                    if (value == null) path.Stack.Add(field.Read(id));
                    else
                    {
                        if (x.Operand == link) path.Heap = field.Write(id, value);
                        else path.Right = field.Write(id, value);
                        path.Written = true;
                    }
                    return true;
                }
                return Run(st, 1, outer, false, Access, summarizeLoop: Follow);
            }

            for (int size = 0; size <= 4; size++)
            foreach (var tree in Shapes(0, size))
            {
                var cells = new Dictionary<Val, (Val Left, Val Right)>();
                var order = new List<Val>();
                var shape = new List<string>();
                Val Build(SampleTree? node)
                {
                    shape.Add(node == null ? "_" : "x");
                    if (node == null) return Nil;
                    var id = Id((uint)order.Count + 1);
                    order.Add(id);
                    cells[id] = (Build(node.Left), Build(node.Right));
                    return id;
                }
                var input = Build(tree);
                example = $"preorder [{string.Join(",", shape)}]";
                var st = new Path(Cond.True, new(S, id => cells[id].Left))
                {
                    Right = new(S, id => cells[id].Right), Slots = new() { [Input] = input }
                };
                for (int k = 0; k <= size && st.Get(Input) != Nil; k++)
                {
                    var paths = Step(st, Nil, Nil);
                    if (failed) return;
                    if (paths is not [var step]) throw Bad(outer);
                    st = step;
                }
                if (st.Get(Input) != Nil) continue;
                var actual = input;
                foreach (var id in order)
                {
                    Check(st.Guard, Eq(actual, id), outer, "wrong node identity or preorder");
                    if (failed) return;
                    Check(st.Guard, Eq(st.Heap.Read(id), Nil), outer, "retains a first child");
                    if (failed) return;
                    actual = st.Right!.Read(id);
                }
                Check(st.Guard, Eq(actual, Nil), outer, "non-null traversal tail");
                if (failed) return;
            }

            // The empty input immediately returns. In every other case
            // remove the current root and leave one disjoint tree with the
            // exact remaining preorder. Its size drops by one. The endpoint
            // of a nonempty left subtree may alias that child's root.
            example = null;
            proof._bodyPaths.Add(Cond.True);
            root = Id(1);
            foreach (var left in new[] { Nil, Id(2) })
            foreach (var right in new[] { Nil, Id(3) })
            foreach (var last in left == Nil ? new[] { Nil } : new[] { left, Id(4) })
            {
                var head = new Path(Cond.True, new(S, _ => left))
                {
                    Right = new(S, id => id == root ? right : Nil), Slots = new() { [Input] = root }
                };
                var next = left == Nil ? right : left;
                foreach (var path in Step(head, left, last))
                {
                    Check(path.Guard, Eq(path.Heap.Read(root), Nil), outer, "retains a first child");
                    Check(path.Guard, Eq(path.Right!.Read(root), next), outer, "wrong preorder successor");
                    Check(path.Guard, Eq(path.Get(Input), next), outer, "cursor must advance to the preorder successor");
                    if (last != Nil)
                        Check(path.Guard, Eq(path.Right.Read(last), right), outer, "lost the second subtree");
                }
            }
        }
    }
}
