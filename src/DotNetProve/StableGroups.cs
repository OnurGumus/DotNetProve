using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // Each output is a segment starting after a sentinel and ending
        // at a cursor. Its open end may still contain an old input link.
        // A singleton aliases its first and last node. A longer segment
        // hides every internal link, which the body must leave untouched.
        readonly record struct Group(Val Dummy, int Slot, Val First, Val Tail);

        public void VerifyStableGroups(string node, int key, StableGroups groups)
        {
            paired = true;
            ReadLoop();
            if (header < 0 || cursor != Input ||
                code.Take(jump).Any(x => !x.StoresLocal && !x.LoadsLocal && x.Code is not (Newobj or Dup)) ||
                code.Skip(header).Any(x => x.Code == Newobj))
                throw new Unsupported("expected a single input cursor and two output sentinels");
            ValidateLeaves(node);
            int allocations = 0;
            bool Allocate(Path path, Instruction x)
            {
                if (x.Code != Newobj) return false;
                path.Stack.Add(Id((uint)++allocations));
                return true;
            }
            var empty = PairFrame(Nil, Nil, new(S, _ => Nil), Cond.True);
            if (Run(empty, 0, jump, false, Allocate) is not [var init] || allocations != 2) throw Bad(jump);
            var tails = code.GetRange(header, test - header).Select(Store).OfType<int>()
                .Where(i => i >= 0 && init.Slots.ContainsKey(i)).Distinct().ToArray();
            if (tails.Length != 2 || init.Get(tails[0]) == init.Get(tails[1])) throw Bad(jump);

            Cond SecondGroup(Val value, Val pivot)
            {
                var result = S.Compare(groups.Greater ? "bvsgt" : "bvslt", value, pivot);
                return groups.Negated ? S.Not(result) : result;
            }

            // The concrete interpreter uses the same loads and stores as
            // the inductive step. Only complete executions can refute.
            Val unknown = Id(ulong.MaxValue);
            List<Path> Execute(Path path, bool finish, Func<Val, Val> keyAt, params Val[] exposed)
            {
                bool Access(Path st, Instruction x)
                {
                    if (IntLiteral(x) is int literal)
                    {
                        st.Stack.Add(Smt.Const((uint)literal, 32));
                        return true;
                    }
                    if (x.Code is not (Ldfld or Stfld)) return false;
                    int at = code.IndexOf(x);
                    var value = x.Code == Stfld ? st.Pop() : null;
                    var id = st.Pop();
                    if (id == Nil)
                    {
                        RequireStep(st, Cond.False, at, "dereferences null");
                        return true;
                    }
                    if (example == null && !exposed.Contains(id))
                        throw new Unsupported("field access inside a grouped segment");
                    if (x.Operand == key && value == null) st.Stack.Add(keyAt(id));
                    else if (x.Operand != link) throw Bad(at);
                    else if (value != null) st.Heap = st.Heap.Write(id, value);
                    else
                    {
                        var next = st.Heap.Read(id);
                        if (next == unknown) throw new Unsupported("reads the open end of a grouped segment");
                        st.Stack.Add(next);
                    }
                    return true;
                }
                return finish ? Run(path, exit, code.Count, true, Access) : Run(path, header, test, false, Access);
            }

            int? firstTail = null;
            void Sample(int[] keys)
            {
                example = $"chain [{string.Join(",", keys)}], pivot 0";
                Val Key(Val id) => Smt.Const(id.K <= 2 ? 0 : (uint)keys[(int)id.K!.Value - 3], 32);
                Val Next(Val id) => id.K >= 3 && id.K < (ulong)keys.Length + 2 ? Inc(id) : Nil;
                var st = init.Copy(Cond.True);
                st.Heap = new(S, Next);
                st.Slots[Input] = keys.Length == 0 ? Nil : Id(3);
                st.Slots[Second] = Smt.Const(0, 32);
                for (int i = 0; st.Get(Input) != Nil; i++)
                {
                    if (i > keys.Length || Execute(st, false, Key) is not [var step]) return;
                    st = step;
                    // Propose which tail represents false. The full step
                    // below has to establish this for every key and pivot.
                    if (keys.Length == 1 && SecondGroup(Key(Id(3)), Smt.Const(0, 32)).K == false &&
                        tails.Where(t => st.Get(t) == Id(3)).ToArray() is [var tail]) firstTail = tail;
                }
                if (Execute(st, true, Key) is not [var end]) return;
                var actual = end.Result!;
                var input = Enumerable.Range(0, keys.Length).Select(i => Id((uint)i + 3));
                foreach (var item in input.OrderBy(i => SecondGroup(Key(i), Smt.Const(0, 32)).K!.Value))
                {
                    Check(end.Guard, Eq(actual, item), end.ReturnedAt, "wrong node identity or order");
                    if (failed) return;
                    actual = end.Heap.Read(actual);
                }
                Check(end.Guard, Eq(actual, Nil), end.ReturnedAt, "wrong successor or non-null tail");
            }
            for (int n = 0, count = 1; n <= 4; n++, count *= 3)
            for (int pattern = 0; pattern < count; pattern++)
            {
                int digits = pattern;
                var keys = new int[n];
                for (int i = 0; i < n; i++, digits /= 3) keys[i] = digits % 3 - 1;
                Sample(keys);
                if (failed) return;
            }
            example = null;
            if (firstTail == null) throw new Unsupported("no candidate output cursor for a stable grouping");
            var value = S.Fresh("group_key", 32);
            var pivot = S.Fresh("group_pivot", 32);
            var second = SecondGroup(value, pivot);
            var current = Id(7);
            Val KeyAt(Val id) => id == current ? value : throw new Unsupported("expected the current input key");
            Group Segment(int slot, uint first, int size)
            {
                var dummy = init.Get(slot);
                return new(dummy, slot, size == 0 ? Nil : Id(first),
                    size == 0 ? dummy : Id(size == 1 ? first : first + 1));
            }
            proof._bodyPaths.Add(Cond.True);
            for (int i = 0; i <= 2; i++)
            for (int j = 0; j <= 2; j++)
            {
                var a = Segment(firstTail.Value, 3, i);
                var b = Segment(tails.Single(t => t != firstTail), 5, j);
                Path Head(Val input, Val next)
                {
                    var st = init.Copy(Cond.True);
                    st.Slots[Input] = input;
                    st.Slots[Second] = pivot;
                    st.Slots[a.Slot] = a.Tail;
                    st.Slots[b.Slot] = b.Tail;
                    st.Heap = new(S, id => id == a.Tail || id == b.Tail ? unknown :
                        id == a.Dummy ? a.First : id == b.Dummy ? b.First : id == current ? next : unknown);
                    return st;
                }
                // Zero, one or many nodes remain. Every successful step
                // consumes exactly the first and appends it to one tail.
                foreach (var next in new[] { Nil, Id(8) })
                foreach (var st in Execute(Head(current, next), false, KeyAt, a.Dummy, b.Dummy, a.Tail, b.Tail, current))
                {
                    Check(st.Guard, Eq(st.Get(Input), next), test, "must advance to the original successor");
                    Check(st.Guard, Eq(st.Get(Second), pivot), test, "grouping pivot changed");
                    void Append(Group g, Cond selected)
                    {
                        if (g.Tail != g.Dummy)
                            Check(st.Guard, Eq(st.Heap.Read(g.Dummy), g.First), test, "lost a grouped prefix");
                        Check(st.Guard, Eq(st.Get(g.Slot), S.Ite(selected, current, g.Tail)), test, "wrong output cursor");
                        Check(S.And(st.Guard, selected), Eq(st.Heap.Read(g.Tail), current), test, "unstable append");
                    }
                    Append(a, S.Not(second));
                    Append(b, second);
                }
                foreach (var st in Execute(Head(Nil, Nil), true, KeyAt, a.Dummy, b.Dummy, a.Tail, b.Tail))
                {
                    Check(st.Guard, Eq(st.Result!, i == 0 ? b.First : a.First), st.ReturnedAt, "wrong group head");
                    if (i != 0) Check(st.Guard, Eq(st.Heap.Read(a.Tail), b.First), st.ReturnedAt, "wrong group join");
                    if (j != 0) Check(st.Guard, Eq(st.Heap.Read(b.Tail), Nil), st.ReturnedAt, "non-null group tail");
                }
            }
        }
    }
}
