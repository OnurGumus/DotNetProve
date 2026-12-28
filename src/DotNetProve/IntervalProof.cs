using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // Find the two reduction variables and the cursor. Execute the
        // initializer, loop body (including the increment) and return value
        // separately. No other state is carried across an iteration.
        (int Point, int Count) ReadIntervalLoop()
        {
            if (code.FindAll(x => x.Code.IsBranch() && x.Target <= x.Pc) is not
                [{ Code: Blt or Blt_s } back]) throw Bad(0);
            header = code.FindIndex(x => x.Pc == back.Target);
            jump = header - 1;
            exit = code.IndexOf(back) + 1;
            test = exit - 5;
            if (jump < 1 || test <= header || exit >= code.Count ||
                code[jump].Code is not (Br or Br_s) || code[jump].Target != code[test].Pc ||
                !code[test].LoadsLocal || code[test + 1].Argument is not (0 or 1) ||
                code[test + 2].Code != Ldlen || code[test + 3].Code != Conv_i4) throw Bad(0);
            cursor = code[test].Local;
            int point = -1, count = -1;
            for (int i = 1; i < jump; ++i)
                if (code[i].StoresLocal && code[i].Local != cursor)
                {
                    if (code[i - 1].Code == Ldelem_i4) point = code[i].Local;
                    else count = code[i].Local;
                }
            if (point < 0 || count < 0 || point == count) throw Bad(0);
            return (point, count);
        }

        public void VerifyIntervals(int limit, bool closed, bool complement, int first, int second)
        {
            intervalQuery = true;
            var (point, count) = ReadIntervalLoop();
            Val starts = new("starts", 0, null), ends = new("ends", 0, null);
            Val zero = Scalar(0), one = Scalar(1);
            Path Entry(Cond guard) => new(guard, new(S, _ => Nil))
            {
                Slots = { [Input] = first == 0 ? starts : ends, [Second] = second == 0 ? starts : ends }
            };

            List<Path> Block(Path entry, Val length, Val index, Val start, Val end, int from, int to)
            {
                bool Execute(Path st, Instruction op)
                {
                    switch (op.Code)
                    {
                        case Ldlen:
                            var array = st.Pop();
                            if (array != starts && array != ends) throw Bad(from);
                            st.Stack.Add(length);
                            break;
                        case Conv_i4 when st.Stack.Count > 0 && st.Stack[^1].Width == 32: break;
                        case Ldelem_i4 when from != exit:
                            if (st.Pop() != index) throw new Unsupported("expected the current sorted row");
                            var column = st.Pop();
                            st.Stack.Add(column == starts ? start : column == ends ? end : throw Bad(from));
                            break;
                        case Ceq or Beq or Beq_s or Bne_un or Bne_un_s
                            when st.Stack.TakeLast(2).Any(v => v.Width != 32):
                        case Starg or Starg_s or Ldnull or Ldc_i8 or Conv_i8: throw Bad(code.IndexOf(op));
                        default: return false;
                    }
                    return true;
                }
                return FoldPaths(entry, null, "", 0, null, 32, true, from, to, from == exit, Execute);
            }

            void Finish(Path path, Val n, Val k)
            {
                // 1 <= k <= n, so both the result and its complement fit.
                var expected = complement ? S.Binary("bvsub", n, k) : k;
                foreach (var done in Block(path, n, n, zero, zero, exit, code.Count))
                    Check(done.Guard, Eq(done.Result!, expected), done.ReturnedAt, "wrong packing or cover size");
            }

            // For two rows, a common point is equivalent to an intersection.
            // Replay the actual code on sorted examples with distinct ends
            // so that no particular tie-breaking by the library is assumed.
            void Replay(int left)
            {
                bool pair = limit >= 2;
                var n = Scalar(pair ? 2 : 1);
                example = pair ? $"intervals [[-1,0],[{left},2]]" : "intervals [[-1,0]]";
                foreach (var init in Block(Entry(Cond.True), n, zero, Scalar(-1), zero, 0, jump))
                {
                    if (init.Get(cursor) != one) continue;
                    if (!pair) Finish(init, n, one);
                    else foreach (var step in Block(init, n, one, Scalar(left), Scalar(2), header, test))
                        if (step.Get(cursor) == n)
                            Finish(step, n, Scalar(left > 0 || left == 0 && !closed ? 2 : 1));
                }
            }
            Replay(0);
            if (limit >= 2 && !failed) Replay(-1);
            if (limit >= 2 && !failed) Replay(1);
            if (failed) return;
            example = null;

            // Certificate for a prefix of i rows: k disjoint members and
            // k hitting points. The greatest point p is the last selected
            // right endpoint. All selected members end at or before p.
            Val n = S.Fresh("intervals", 32), i = S.Fresh("prefix", 32), k = S.Fresh("packed", 32);
            Val p = S.Fresh("point", 32), a = S.Fresh("start", 32), b = S.Fresh("end", 32);
            Cond size = S.And(Le(one, n), Le(n, Scalar(limit)));
            Cond row = S.And(size, S.Compare("bvslt", a, b));
            proof._bodyPaths.Add(row);
            foreach (var init in Block(Entry(row), n, zero, a, b, 0, jump))
                Check(init.Guard, S.And(Eq(init.Get(cursor), one),
                    S.And(Eq(init.Get(count), one), Eq(init.Get(point), b))), jump, "invalid singleton certificate");

            Path Prefix(Val length, Cond guard)
            {
                var path = Entry(guard);
                path.Slots[point] = p;
                path.Slots[count] = k;
                path.Slots[cursor] = length;
                return path;
            }

            // Sort gives p <= b. Either retain the witnesses and prove
            // that p hits this row, or extend BOTH by one. In the latter
            // case the row must miss every prior selected member and b
            // must be a fresh hitting point. Equal ends need no tie rule.
            var before = S.And(row, S.And(S.Compare("bvsle", p, b),
                S.And(Le(one, k), S.And(Le(k, i), Lt(i, n)))));
            foreach (var step in Block(Prefix(i, before), n, i, a, b, header, test))
            {
                var hit = S.Compare(closed ? "bvsle" : "bvslt", a, p);
                var stay = S.And(hit, S.And(Eq(step.Get(point), p), Eq(step.Get(count), k)));
                var grow = S.And(S.Not(hit), S.And(Eq(step.Get(point), b),
                    Eq(step.Get(count), S.Binary("bvadd", k, one))));
                Check(step.Guard, S.And(Eq(step.Get(cursor), S.Binary("bvadd", i, one)), S.Or(stay, grow)),
                    test, "fails to preserve disjoint members and covering points");
            }
            Finish(Prefix(n, S.And(size, S.And(Le(one, k), Le(k, n)))), n, k);
        }
    }
}
