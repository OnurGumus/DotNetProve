using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    sealed record ListFoldLoop(int Cursor, int Tail, int Total, int Start, int Store, int Exit, bool ReadsHead, int[] Temps, bool Assumes);

    // fsc can inline List.fold. Match the initial tail read as well as the
    // back edge so an unrelated or stale tail cannot determine the length.
    Dictionary<int, ListFoldLoop>? ListFoldLoops(Frame f, List<Instruction> code)
    {
        Dictionary<int, ListFoldLoop>? loops = null;
        bool Getter(Instruction x, string name)
        {
            if (x.Code != ILOpCode.Call) return false;
            var c = world.Resolve(f.Method.M, MetadataTokens.EntityHandle(x.Operand));
            return c.ReferencedAssembly == "FSharp.Core" && c.HasThis && c.Sig.ParameterTypes.Length == 0
                && Short(c.Key) == ListType + "::get_" + name;
        }
        for (int k = 0; k < code.Count; k++)
        {
            var back = code[k];
            if (back.Code is not (ILOpCode.Brtrue or ILOpCode.Brtrue_s) || back.Target >= back.Pc) continue;
            int first = code.FindIndex(x => x.Pc == back.Target);
            if (first < 4 || k - first < 8) continue;
            var loop = code.GetRange(first - 4, k - first + 4);
            // tail <- cursor.TailOrNull; br test
            // update; stloc total; cursor <- tail; tail <- cursor.TailOrNull
            // test: ldloc tail; brtrue update
            if (!loop[0].LoadsLocal || !Getter(loop[1], "TailOrNull") || !loop[2].StoresLocal
                || loop[3].Code is not (ILOpCode.Br or ILOpCode.Br_s) || loop[3].Target != loop[^1].Pc
                || !loop[^7].StoresLocal) continue;
            int cursor = loop[0].Local, tail = loop[2].Local, total = loop[^7].Local;
            Slot slot = f.LocalSlots[total];
            if (cursor == tail || f.LocalSlots[cursor].Kind != 'l' || f.LocalSlots[cursor] != f.LocalSlots[tail]
                || f.LocalRegion[cursor] >= 0 || f.LocalRegion[tail] >= 0 || f.LocalRegion[total] >= 0
                || !ScalarAccumulator(slot) && AccumulatorLayout(slot) == null
                || !loop[^6].LoadsLocal || loop[^6].Local != tail || !loop[^5].StoresLocal || loop[^5].Local != cursor
                || !loop[^4].LoadsLocal || loop[^4].Local != cursor || !Getter(loop[^3], "TailOrNull")
                || !loop[^2].StoresLocal || loop[^2].Local != tail || !loop[^1].LoadsLocal || loop[^1].Local != tail)
                continue;

            // The head can disappear entirely when counting. Otherwise
            // supply its value on the stack before evaluating the update.
            bool head = loop[4].LoadsLocal && loop[4].Local == cursor && Getter(loop[5], "HeadOrDefault");
            int start = head ? 6 : 4;
            if (start >= loop.Count - 7) continue;
            var body = loop.GetRange(start, loop.Count - 7 - start);
            var temps = new List<int>();
            bool allowed = true, assumes = false;
            for (int j = 0; j < body.Count; j++)
            {
                var x = body[j];
                if (x.Local == cursor || x.Local == tail) allowed = false;
                if (x.StoresLocal)
                {
                    int t = x.Local;
                    if (t == total || !ArrayTemporary(f, code, body, j)) allowed = false;
                    temps.Add(t);
                }
                else if (!ReadsTemporary(body, j, temps) && !FoldLoopExpression(f.Method.M, x, slot, loop[^7].Pc, ref assumes))
                    allowed = false;
            }
            if (allowed)
                (loops ??= new())[loop[0].Pc] = new(cursor, tail, total, body[0].Pc, loop[^7].Pc, back.End, head, temps.ToArray(), assumes);
        }
        return loops;
    }

    void RunListFold(ListFoldLoop loop, Frame f, State st, Action<State> add)
    {
        Val source = st.Locals[loop.Cursor];
        NumericGuard(st, _s.Not(Smt.NullOf(source)), "calls Microsoft.FSharp.Collections.ListModule::Fold on null", f, st.Pc);
        if (st.Path.K == false) return;
        if (loop.Assumes) throw new Unsupported("fold requires a read-only accumulator function");
        ListV items = source.List ?? throw new Unsupported("fold on an unknown F# list");
        Slot slot = f.LocalSlots[loop.Total];
        st.Locals[loop.Total] = FoldItems(st, items, slot, st.Locals[loop.Total], (acc, value, path) =>
        {
            var body = st.Fork(loop.Start, path);
            body.Stack.Clear();
            if (loop.ReadsHead) body.Stack.Add(value);
            body.Locals[loop.Total] = acc;
            return ReductionStep(f, st, body, loop.Store, slot, acc);
        });
        foreach (int t in loop.Temps)
            if (f.LocalRegion[t] < 0)
                st.Locals[t] = f.LocalSlots[t].Kind == 'r' ? DeadTemporary() : FoldValue(f.LocalSlots[t]);
        st.Locals[loop.Cursor] = ListValue(new(ZeroIndex, items.At));
        st.Locals[loop.Tail] = NullLiteral;
        st.Pc = loop.Exit;
        add(st);
    }
}
