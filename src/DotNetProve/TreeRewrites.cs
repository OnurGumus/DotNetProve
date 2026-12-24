using System.Collections.Immutable;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // For a strictly ordered input, preserving the set and strict
        // order is exactly preserving the in-order sequence. With only
        // link reads and writes, node identities can stand for their keys.
        public void VerifyKeyPreservation(int other)
        {
            rightLink = other;
            booleanQuery = true;
            var pending = new Queue<(Val Root, ImmutableDictionary<Val, (Val Left, Val Right)> Open)>();
            pending.Enqueue((Nil, ImmutableDictionary<Val, (Val, Val)>.Empty));
            pending.Enqueue((Id(1), ImmutableDictionary<Val, (Val, Val)>.Empty));
            int cases = 0;
            while (pending.TryDequeue(out var input))
            {
                if (++cases > 128) throw new Unsupported("too many tree rewrite cases");
                var open = input.Open;
                // An unopened non-null subtree is a single sequence block.
                // Assign consecutive keys in order. Choosing a singleton
                // for each such block also gives a concrete input on failure.
                var ranks = new Dictionary<Val, int>();
                (Val Left, Val Right) Links(Val id) => open.GetValueOrDefault(id, (Nil, Nil));
                string Rank(Val id)
                {
                    if (id == Nil) return "_";
                    var (a, b) = Links(id);
                    var left = Rank(a);
                    int key = ranks.Count;
                    ranks.Add(id, key);
                    return $"{key},{left},{Rank(b)}";
                }
                example = $"preorder [{Rank(input.Root)}]";
                var entry = new Path(Cond.True, new(S, id => Links(id).Left))
                {
                    Right = new(S, id => Links(id).Right),
                    Keys = new(S, id => Smt.Const((uint)ranks[id], 32)),
                    Slots = { [Input] = input.Root }
                };
                bool split = false;
                bool Access(Path st, Instruction x)
                {
                    if (x.Code is not (Ldfld or Stfld)) return false;
                    int offset = x.Code == Stfld ? 2 : 1;
                    if (st.Stack.Count < offset || x.Operand != link && x.Operand != other)
                        throw Bad(code.IndexOf(x));
                    var id = st.Stack[^offset];
                    if (id == Nil || open.ContainsKey(id)) return TreeSetOp(st, x);

                    // A first read or write inside a block needs its original
                    // children. Restart from the original heap with all four
                    // possibilities, including an overwritten nonempty link.
                    if (!ranks.ContainsKey(id)) throw Bad(code.IndexOf(x));
                    var next = 2 * (uint)open.Count + 2;
                    foreach (var left in new[] { Nil, Id(next) })
                    foreach (var right in new[] { Nil, Id(next + 1) })
                        pending.Enqueue((input.Root, open.Add(id, (left, right))));
                    split = true;
                    st.Guard = Cond.False;
                    return true;
                }

                var paths = Run(entry, 0, code.Count, true, Access);
                if (failed) return;
                if (split) continue;
                if (paths is not [{ Guard.K: true } result]) throw Bad(0);
                // No branch can inspect a key or an unopened block. If
                // every block appears exactly once in the original order,
                // substituting any ordered subtree preserves that order.
                CheckConcreteTree(result, Enumerable.Range(0, ranks.Count));
                if (failed) return;
            }
            example = null;
            proof._bodyPaths.Add(Cond.True);
        }
    }
}
