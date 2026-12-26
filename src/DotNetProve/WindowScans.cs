using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // Each additional element expands every candidate sum in the solver.
    const int MaxWindowWidth = 8;
    readonly HashSet<string> _windowWitnesses = new();

    // Try an extremum over fixed-width windows of signed integers.
    // The inner loop is executed exactly by ProveLoop's ordinary Walk.
    // Only the number of windows needs induction.
    Dictionary<int, Loop>? WindowScans(Frame f, List<Instruction> code)
    {
        if (code.Where(x => x.Code.IsBranch()).ToArray() is not
            [var enter, var start, var inner, var keep, var back] ||
            enter.Code is not (Br or Br_s) || start.Code is not (Br or Br_s) ||
            inner.Code is not (Blt or Blt_s) || back.Code is not (Ble or Ble_s or Blt or Blt_s) ||
            keep.Code is not (Ble or Ble_s or Blt or Blt_s or Bge or Bge_s or Bgt or Bgt_s) ||
            enter.End != back.Target || start.End != inner.Target ||
            inner.End >= keep.Pc || keep.Target <= keep.Pc || keep.Target >= enter.Target ||
            !code.Any(x => x.Pc == keep.Target)) return null;

        var test = code.Where(x => x.Pc >= enter.Target && x.Pc < back.Pc).ToArray();
        if (test is not [{ LoadsLocal: true } cursor, var source, { Code: Ldlen }, { Code: Conv_i4 },
            var offset, { Code: Sub or Sub_ovf }] || IntLiteral(offset) is not int distance ||
            (uint)source.Argument >= f.ArgSlots.Length ||
            f.ArgSlots[source.Argument] is not { Type: "array", Elem: "Int32" }) return null;

        // Require j = 0, j < width and one unconditional j++ with no
        // other assignment to j. None of the inner branches can bypass
        // the increment or change its initial value.
        var init = code.Where(x => x.Pc >= enter.End && x.Pc < start.Pc).ToArray();
        var body = code.Where(x => x.Pc >= start.End && x.Pc < start.Target).ToArray();
        var condition = code.Where(x => x.Pc >= start.Target && x.Pc < inner.Pc).ToArray();
        if (condition is not [{ LoadsLocal: true } j, var bound] || IntLiteral(bound) is not int width ||
            width is < 1 or > MaxWindowWidth || distance != (back.Code is Ble or Ble_s ? width : width - 1) ||
            init is not [.., { Code: Ldc_i4_0 }, { StoresLocal: true } reset] || reset.Local != j.Local ||
            body is not [.., { LoadsLocal: true } load, { Code: Ldc_i4_1 }, { Code: Add or Add_ovf },
                { StoresLocal: true } increment] || load.Local != j.Local || increment.Local != j.Local ||
            body.Any(x => x.StoresLocal && x.Local == j.Local && x != increment) ||
            !body.Any(x => x.Code == Ldelem_i4) || j.Local == cursor.Local) return null;

        var compare = code.Where(x => x.Pc >= inner.End && x.Pc < keep.Pc).ToArray();
        var update = code.Where(x => x.Pc >= keep.End && x.Pc < keep.Target).ToArray();
        if (compare is not [{ LoadsLocal: true } lhs, { LoadsLocal: true } rhs] ||
            update is not [{ LoadsLocal: true } sum, { StoresLocal: true } best] ||
            sum.Local == best.Local || !(lhs.Local == sum.Local && rhs.Local == best.Local ||
                lhs.Local == best.Local && rhs.Local == sum.Local)) return null;
        bool maximum = (keep.Code is Ble or Ble_s or Blt or Blt_s) == (lhs.Local == sum.Local);

        var loop = new Loop(enter.End, enter, enter.Target, back.End, -1);
        foreach (var x in code.Where(x => x.Pc >= loop.Header && x.Pc < loop.Test))
        {
            if (x.StoresLocal) loop.Modified.Add((false, x.Local));
            else if (!x.LoadsLocal && x.Argument < 0 && !x.Code.IsBranch() && IntLiteral(x) == null &&
                x.Code is not (Ldelem_i4 or Add or Add_ovf or Sub or Sub_ovf or Conv_i8)) return null;
        }
        if (loop.Modified.Any(x => (uint)x.Slot >= f.LocalSlots.Length ||
            f.LocalSlots[x.Slot] != ScalarSlot("Int32") && f.LocalSlots[x.Slot] != ScalarSlot("Int64")) ||
            !loop.Modified.Contains((false, cursor.Local)) ||
            f.LocalSlots[cursor.Local] != ScalarSlot("Int32") || f.LocalSlots[j.Local] != ScalarSlot("Int32") ||
            f.LocalSlots[best.Local] != ScalarSlot("Int64") || f.LocalSlots[sum.Local] != ScalarSlot("Int64")) return null;

        bool Applicable(State st) =>
            ProofRules.LoopContext(st.Stack.Count, _quiet, _constructing, _indices.Count, !_cctorOf.IsNil) &&
            st.Locals[cursor.Local].K == 0 && st.Args[source.Argument] is { Span: { ElemBytes: 4, Length.K: null } } a &&
            WholeArray(a) != null && Smt.NullOf(a).K == false && !BoundedScan(st, a.Span.Length);

        Val Generate(LoopFacts facts)
        {
            var head = facts.Head;
            var array = head.Args[source.Argument].Span!;
            Val i = head.Locals[cursor.Local], value = head.Locals[best.Local];
            Val shift = Smt.Const((ulong)width - 1, 32);
            Val end = _s.Binary("bvadd", i, shift);
            Val Sum(Val k)
            {
                Val total = Smt.Const(0, 64);
                for (int d = 0; d < width; d++)
                {
                    Val index = _s.Binary("bvsub", k, Smt.Const((ulong)d, 32));
                    // Match ldelem's signed index extension so the same
                    // memory reads simplify together in the solver.
                    Val item = ElementOf(head, array, _s.Resize(index, 64, true));
                    total = _s.Binary("bvadd", total, _s.Resize(item, 64, true));
                }
                return total;
            }

            // Use the last element as a window's index. No completed
            // window means the original seed is still the result.
            Cond empty = _s.Not(_s.NonZero(i));
            facts.Add(_s.Compare("bvule", i, array.Length));
            facts.Add(_s.Or(empty, _s.Compare("bvule", end, array.Length)));
            facts.Add(_s.Or(_s.NonZero(i), _s.Compare("=", value, facts.Entry.Locals[best.Local])));
            var order = new ScoreOrder(_s, Minimum: !maximum);
            Cond InBound(Val k) => order.Covers(value, Sum(k));
            if (facts.Assuming)
                facts.Add(facts.All(shift, end, InBound));
            else
            {
                // Split the same universal claim at its final index.
                // Earlier sums and the newly computed sum require
                // different instances of the induction hypothesis.
                Val last = _s.Binary("bvsub", end, Smt.Const(1, 32));
                facts.Add(facts.All(shift, last, InBound));
                facts.Add(_s.Or(empty, InBound(last)));
            }
            var attained = facts.Any(shift, end, k => _s.Compare("=", Sum(k), value));
            if (facts.Assuming) _windowWitnesses.Add(attained.Smt);
            facts.Add(_s.Or(empty, attained));
            return _s.Resize(_s.Binary("bvsub", array.Length, i), 64, true);
        }

        return new() { [loop.Cut] = InferReadOnly(loop, new(Generate, Applicable: Applicable)) };
    }
}
