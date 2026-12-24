using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // A search over pairs visits whole rows and a prefix of the current
    // row. The inner upper bound can be the row index or an array length.
    // The comparison only suggests a predicate. Execute both original
    // loops to check every transition, including the early return.
    Dictionary<int, Loop>? PairScans(Frame f, List<Instruction> code)
    {
        if (code.Where(x => x.Code.IsBranch()).ToArray() is not
            [var enter, var row, var branch, var innerBack, var outerBack] ||
            enter.Code is not (Br or Br_s) || row.Code is not (Br or Br_s) ||
            branch.Code is not (>= Beq_s and <= Blt_un_s or >= Beq and <= Blt_un) ||
            innerBack.Code is not (Blt or Blt_s) || outerBack.Code is not (Blt or Blt_s) ||
            enter.End != outerBack.Target || row.End != innerBack.Target ||
            branch.Target <= branch.Pc || branch.Target >= row.Target || innerBack.End >= enter.Target ||
            !code.Any(x => x.Pc == branch.Target) ||
            !code.Any(x => x.Pc > branch.Pc && x.Pc < branch.Target && x.Code == Ret)) return null;

        var outer = new Loop(enter.End, enter, enter.Target, outerBack.End, -1);
        var inner = new Loop(row.End, row, row.Target, innerBack.End, -1);
        foreach (var x in code.Where(x => x.Pc >= outer.Header && x.Pc < outer.Test))
        {
            if (x.StoresLocal)
            {
                // A foreach saves the inner array once per row. The only
                // entry to the row precedes this store, and the child
                // back edge stays entirely within its live range.
                if (x.Pc < row.Pc && f.LocalSlots[x.Local].Type == "array" &&
                    code.Where(u => u.Local == x.Local && u != x).All(u =>
                        u.LoadsLocal && u.Pc > x.Pc && u.Pc < inner.Exit)) continue;
                if (f.LocalSlots[x.Local] != ScalarSlot("Int32")) return null;
                outer.Modified.Add((false, x.Local));
                if (x.Pc >= inner.Header && x.Pc < inner.Test) inner.Modified.Add((false, x.Local));
            }
            else if (!x.LoadsLocal && x.Argument < 0 && !x.Code.IsBranch() && IntLiteral(x) == null &&
                x.Code is not (Ldelem_i4 or Add or Add_ovf or Sub or Sub_ovf or Ldlen or Conv_i4 or Ret)) return null;
        }

        // Resolve a length test back to its argument, including the
        // compiler's single-assignment array locals for foreach.
        int Definition(Instruction load)
        {
            var stores = code.Where(x => x.StoresLocal && x.Local == load.Local).ToArray();
            return stores is [var store] && store.Pc < load.Pc ? code.IndexOf(store) - 1 : -1;
        }

        int ArrayArgument(Instruction load)
        {
            if (load.LoadsLocal)
            {
                int p = Definition(load);
                if (p < 0) return -1;
                load = code[p];
            }
            int arg = load.Argument;
            return (uint)arg < f.ArgSlots.Length && f.ArgSlots[arg] is { Type: "array", Elem: "Int32" } ? arg : -1;
        }

        var tests = code.Where(x => x.Pc >= outer.Test && x.Pc < outerBack.Pc).ToArray();
        if (tests is not [{ LoadsLocal: true } i, var source, { Code: Ldlen }, { Code: Conv_i4 }]) return null;
        int a = ArrayArgument(source);
        var columns = code.Where(x => x.Pc >= inner.Test && x.Pc < innerBack.Pc).ToArray();
        if (columns.Length == 0 || !columns[0].LoadsLocal) return null;
        int left = i.Local, right = columns[0].Local;
        bool triangle = columns is [_, { LoadsLocal: true } limit] && limit.Local == left;
        int b = triangle ? a : columns is [_, var other, { Code: Ldlen }, { Code: Conv_i4 }] ? ArrayArgument(other) : -1;
        if (a < 0 || b < 0 || left == right || !outer.Modified.Contains((false, left)) ||
            !inner.Modified.Contains((false, right)) || inner.Modified.Contains((false, left))) return null;

        // Read the two operands backwards, either directly from the
        // arrays or through the compiler's foreach element locals.
        bool Element(ref int p, int array, int index)
        {
            if (p < 0) return false;
            bool local = code[p].LoadsLocal;
            int end = local ? Definition(code[p]) : p;
            if (end < 2 || code[end].Code != Ldelem_i4 || !code[end - 1].LoadsLocal ||
                code[end - 1].Local != index || ArrayArgument(code[end - 2]) != array) return false;
            p -= local ? 1 : 3;
            return true;
        }
        int operand = code.IndexOf(branch) - 1;
        if (!Element(ref operand, b, right) || !Element(ref operand, a, left)) return null;

        bool Applicable(State st)
        {
            bool Eligible(Val v) => v.Span is { ElemBytes: 4, Length.K: null } array &&
                WholeArray(v) != null && Smt.NullOf(v).K == false && !BoundedScan(st, array.Length);
            return ProofRules.LoopContext(st.Stack.Count, _quiet, _constructing, _indices.Count, !_cctorOf.IsNil) &&
                st.Locals[left].K == (triangle ? 1UL : 0UL) && Eligible(st.Args[a]) &&
                (a == b || Eligible(st.Args[b]));
        }

        Val Generate(LoopFacts facts, bool wholeRows)
        {
            var head = facts.Head;
            var x = head.Args[a].Span!;
            var y = head.Args[b].Span!;
            Val zero = Smt.Const(0, 32), one = Smt.Const(1, 32);
            Val r = head.Locals[left], c = head.Locals[right];
            Val Columns(Val k) => triangle ? k : y.Length;
            Cond Continue(Val k, Val l)
            {
                int op = (int)branch.Code;
                var test = _s.Compare(InstructionSemantics.BranchOperator(op), facts.At(head, x, k), facts.At(head, y, l));
                return InstructionSemantics.NegatesTest(op) ? _s.Not(test) : test;
            }
            if (wholeRows)
            {
                var fits = _s.Compare("bvule", r, x.Length);
                facts.Add(triangle ? _s.Or(_s.Compare("=", r, one), fits) : fits);
                facts.Add(facts.All(zero, r, k => facts.All(zero, Columns(k), l => Continue(k, l))));
            }
            else
            {
                if (facts.Assuming) _pairIndices.Add((r.Smt, c.Smt));
                facts.Add(_s.Compare("bvule", c, Columns(r)));
                facts.Add(facts.All(zero, c, l => Continue(r, l)));
            }
            var remaining = wholeRows ? _s.Binary("bvsub", x.Length, r) : _s.Binary("bvsub", Columns(r), c);
            return _s.Resize(remaining, 64, true);
        }

        outer.Children.Add(inner.Cut, InferReadOnly(inner, new(facts => Generate(facts, false))));
        return new() { [outer.Cut] = InferReadOnly(outer, new(facts => Generate(facts, true), Applicable: Applicable)) };
    }
}
