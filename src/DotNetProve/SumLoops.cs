using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    // Optimized F# Array.sum, Array.sumBy and Array.fold share the same
    // forward loop. Specialize a checked sum only if its projection does
    // not depend on the running total. Otherwise execute the whole update.
    sealed record ReductionLoop(int Index, int Total, Instruction Source, int Start, int Store, int Exit,
        int[] Temps, int Projection, int Add, bool Assumes);

    Dictionary<int, ReductionLoop>? ReductionLoops(Frame f, List<Instruction> code)
    {
        Dictionary<int, ReductionLoop>? loops = null;
        foreach (var back in code.Where(x => (x.Code is ILOpCode.Blt_s or ILOpCode.Blt) && x.Target < x.Pc))
        {
            var loop = code.Where(x => x.Pc >= back.Target && x.Pc < back.Pc && x.Code != ILOpCode.Nop).ToList();
            // update; stloc total
            // ldloc i; ldc.i4.1; add; stloc i
            // ldloc i; array; ldlen; conv.i4; blt body
            if (loop.Count < 12 || !loop[^9].StoresLocal || !loop[^4].LoadsLocal) continue;
            int total = loop[^9].Local, index = loop[^4].Local;
            var source = loop[^3];
            Slot slot = f.LocalSlots[total];
            if (total == index || f.LocalRegion[total] >= 0 || f.LocalRegion[index] >= 0
                || f.LocalSlots[index] != ScalarSlot("Int32")
                || !ScalarAccumulator(slot) && AccumulatorLayout(slot) == null
                || !loop[^8].LoadsLocal || loop[^8].Local != index || loop[^7].Code != ILOpCode.Ldc_i4_1
                || loop[^6].Code != ILOpCode.Add || !loop[^5].StoresLocal || loop[^5].Local != index
                || source.Argument < 0 && !source.LoadsLocal
                || loop[^2].Code != ILOpCode.Ldlen || loop[^1].Code != ILOpCode.Conv_i4)
                continue;
            var body = loop.GetRange(0, loop.Count - 9);
            var last = body[^1];
            bool sum = ScalarAccumulator(slot) && !EnumState(slot) && body[0].LoadsLocal && body[0].Local == total && slot.Type != "Boolean"
                && (slot.Number == NumberKind.Decimal
                    ? last.Code == ILOpCode.Call && SumExpression(f.Method.M, last)
                        && world.Resolve(f.Method.M, MetadataTokens.EntityHandle(last.Operand)).Key
                            == "System.Decimal::op_Addition(System.Decimal,System.Decimal)System.Decimal"
                    : last.Code == ILOpCode.Add_ovf)
                && body.Skip(1).All(x => x.Local != total && x.Target <= last.Pc);

            // The compiler can save the old state and element in temporaries.
            // Each assignment must dominate every use, with no
            // dependence on its previous iteration.
            var temps = new List<int>();
            bool allowed = true, assumes = false, element = false;
            for (int j = 0; j < body.Count; j++)
            {
                var x = body[j];
                if (j >= 2 && (x.Code is (>= ILOpCode.Ldelem_i1 and <= ILOpCode.Ldelem_i) or ILOpCode.Ldelem or ILOpCode.Ldelem_ref)
                    && body[j - 1].LoadsLocal && body[j - 1].Local == index
                    && (source.LoadsLocal ? body[j - 2].LoadsLocal && body[j - 2].Local == source.Local
                                         : body[j - 2].Argument == source.Argument))
                    element = true;
                if (x.StoresLocal)
                {
                    // A sum may cache the item just loaded above the total
                    // (total, array, index, ldelem, stloc). A fold can save
                    // the total itself. Run its whole update in that case.
                    if (j != 4 || !element) sum = false;
                    int t = x.Local;
                    if (t == index || t == total || t == source.Local || !ArrayTemporary(f, code, body, j))
                        allowed = false;
                    temps.Add(t);
                }
                else if (!ReadsTemporary(body, j, temps) && !FoldLoopExpression(f.Method.M, x, slot, loop[^9].Pc, ref assumes))
                    allowed = false;
            }
            if (!allowed || !sum && !element) continue;
            (loops ??= new())[loop[^4].Pc] = new(index, total, source, body[0].Pc, loop[^9].Pc, back.End,
                temps.ToArray(), sum ? body[1].Pc : -1, last.Pc, assumes);
        }
        return loops;
    }

    bool RunReduction(ReductionLoop loop, Frame f, State st, Action<State> add)
    {
        Val initial = st.Locals[loop.Total];
        if (st.Locals[loop.Index].K != 0) return false;
        var load = loop.Source;
        Val source = load.Argument >= 0 ? st.Args[load.Argument] : st.Locals[load.Local];
        if (WholeArray(source) is null) return false;
        NumericGuard(st, _s.Not(Smt.NullOf(source)), "reads the length of null", f, load.Pc);
        var length = ReadArrayLength(st, source, f, load.Pc);
        if (st.Path.K == false) return true;
        if (loop.Assumes) throw new Unsupported("fold requires a read-only accumulator function");
        Slot slot = f.LocalSlots[loop.Total];
        bool sum = loop.Projection >= 0 && (initial.Number == NumberKind.Decimal || initial.K == 0);
        Val Update(Val acc, Val i, Cond path)
        {
            int start = sum ? loop.Projection : loop.Start, end = sum ? loop.Add : loop.Store;
            var body = st.Fork(start, path);
            body.Stack.Clear();
            body.Locals[loop.Index] = i;
            body.Locals[loop.Total] = acc;
            return ReductionStep(f, st, body, end, slot, acc);
        }
        st.Locals[loop.Total] = sum
            ? Sum(st, f, loop.Add, length, initial, (i, path) => Update(initial, i, path))
            : Fold(st, length, slot, initial, Update);
        // These compiler temporaries are normally dead on exit. Do not let
        // later reads assume they still hold their pre-loop values.
        foreach (int t in loop.Temps)
            if (f.LocalRegion[t] < 0)
                st.Locals[t] = f.LocalSlots[t].Kind == 'r' ? DeadTemporary() : FoldValue(f.LocalSlots[t]);
        st.Locals[loop.Index] = length;
        st.Pc = loop.Exit;
        add(st);
        return true;
    }

    // Both array and list loops leave one new accumulator on the stack.
    Val ReductionStep(Frame f, State st, State body, int end, Slot slot, Val acc)
    {
        int start = body.Pc;
        if (st.FreshArrays.Count >= 2 && st.LoopReads is null) body.LoopReads = [];
        var pending = new Stack<State>();
        pending.Push(body);
        Val result = acc;
        while (pending.TryPop(out var current))
        {
            if (current.Path.K == false) continue;
            if (current.Pc == end)
            {
                if (current.Stack.Count != 1)
                    throw new Unsupported("unexpected stack in a reduction");
                result = _s.Ite(current.Path, FoldState(current.Stack[0], slot, current.Mem), result);
                continue;
            }
            if (current.Pc < start || current.Pc > end)
                throw new Unsupported("a jump out of a reduction");
            Step(f.Method.M, f, current, pending.Push, []);
        }
        if (body.LoopReads is not null && st.LoopReads is null)
            foreach (var read in body.LoopReads)
                UseArray(st, read.Region, read.Method, read.Pc, read.Path);
        return result;
    }
}
