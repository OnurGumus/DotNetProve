using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    // Optimized F# Array.sum and Array.sumBy inline a checked loop.
    // Match the test, update and back edge. The projection may use i and
    // captured values but must be independent of the running total.
    sealed record SumLoop(int Index, int Total, Instruction Source, int Start, int Add, int Exit);

    Dictionary<int, SumLoop> SumLoops(Frame f, List<Instruction> code)
    {
        Dictionary<int, SumLoop> sums = null;
        foreach (var back in code.Where(x => (x.Code is ILOpCode.Blt_s or ILOpCode.Blt) && x.Target < x.Pc))
        {
            var loop = code.Where(x => x.Pc >= back.Target && x.Pc < back.Pc && x.Code != ILOpCode.Nop).ToList();
            // ldloc total; projection; checked add; stloc total
            // ldloc i; ldc.i4.1; add; stloc i
            // ldloc i; array; ldlen; conv.i4; blt body
            if (loop.Count < 12 || !loop[0].LoadsLocal || !loop[^4].LoadsLocal) continue;
            int total = loop[0].Local, index = loop[^4].Local;
            var source = loop[^3];
            Slot slot = f.LocalSlots[total];
            if (total == index || f.LocalRegion[total] >= 0 || f.LocalRegion[index] >= 0
                || f.LocalSlots[index] != ScalarSlot("Int32")
                || !loop[^9].StoresLocal || loop[^9].Local != total
                || !loop[^8].LoadsLocal || loop[^8].Local != index || loop[^7].Code != ILOpCode.Ldc_i4_1
                || loop[^6].Code != ILOpCode.Add || !loop[^5].StoresLocal || loop[^5].Local != index
                || source.Argument < 0 && !source.LoadsLocal
                || loop[^2].Code != ILOpCode.Ldlen || loop[^1].Code != ILOpCode.Conv_i4)
                continue;
            var add = loop[^10];
            if (slot.Number == NumberKind.Decimal)
            {
                if (add.Code != ILOpCode.Call || !SumExpression(f.Method.M, add)
                    || world.Resolve(f.Method.M, MetadataTokens.EntityHandle(add.Operand)).Key
                        != "System.Decimal::op_Addition(System.Decimal,System.Decimal)System.Decimal")
                    continue;
            }
            else if (add.Code != ILOpCode.Add_ovf || slot != ScalarSlot("Int32") && slot != ScalarSlot("Int64"))
                continue;
            if (loop.Skip(1).Take(loop.Count - 11).Any(x => x.Local == total || !SumExpression(f.Method.M, x)
                || x.Code.IsBranch() && x.Target > add.Pc))
                continue;
            (sums ??= new())[loop[^4].Pc] = new(index, total, source, loop[1].Pc, add.Pc, back.End);
        }
        return sums;
    }

    bool RunSum(SumLoop loop, Frame f, State st, Action<State> add)
    {
        Val initial = st.Locals[loop.Total];
        if (st.Locals[loop.Index].K != 0 || initial.Number != NumberKind.Decimal && initial.K != 0)
            return false;
        var load = loop.Source;
        Val source = load.Argument >= 0 ? st.Args[load.Argument] : st.Locals[load.Local];
        if (WholeArray(source) is null) return false;
        NumericGuard(st, _s.Not(Smt.NullOf(source)), "reads the length of null", f, load.Pc);
        if (st.Path.K == false) return true;
        var length = source.Span.Length;
        st.Locals[loop.Total] = Sum(st, f, loop.Add, length, initial, (i, path) =>
        {
            var body = st.Fork(loop.Start, path);
            body.Stack.Clear();
            body.Locals[loop.Index] = i;
            var pending = new Stack<State>();
            pending.Push(body);
            Val projected = initial;
            while (pending.TryPop(out var current))
            {
                if (current.Path.K == false) continue;
                if (current.Pc == loop.Add)
                {
                    if (current.Stack.Count != 1)
                        throw new Unsupported("unexpected stack in an array sum");
                    projected = _s.Ite(current.Path, current.Stack[0], projected);
                    continue;
                }
                if (current.Pc < loop.Start || current.Pc > loop.Add)
                    throw new Unsupported("a jump out of an array sum");
                Step(f.Method.M, f, current, pending.Push, []);
            }
            return projected;
        });
        st.Locals[loop.Index] = length;
        st.Pc = loop.Exit;
        add(st);
        return true;
    }
}
