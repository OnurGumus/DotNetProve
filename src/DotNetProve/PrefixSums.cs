using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // A literal from a caller's range predicate suggests a growth rate.
    // Round up to a power of two for cheap scaling. This is only a guess:
    // the loop must establish the bound and every arithmetic check itself.
    ulong SumScale(SpanV source)
    {
        ulong magnitude = 0;
        foreach (var (_, predicate) in _prefixPredicates)
        {
            if (!predicate.Target!.Clo!.Fields.Values.Any(v => v.Span == source)) continue;
            if (PredicateCode(predicate) is not { } code) continue;
            foreach (var x in code)
                if (IntLiteral(x) is int n) magnitude = Math.Max(magnitude, (ulong)Math.Abs((long)n));
        }
        return System.Numerics.BitOperations.RoundUpToPowerOf2(magnitude);
    }

    // The table contains one boundary more than the input. At boundary i
    // the first i steps have been checked, including their actual stores.
    Inference? SumTable(Frame f, int i, List<Instruction> body, List<Instruction> test)
    {
        if (test is not [var source, { Code: Ldlen }, { Code: Conv_i4 }] || source.Argument < 0 ||
            f.ArgSlots[source.Argument].Elem != "Int32" ||
            body is not [{ LoadsLocal: true } dest, { LoadsLocal: true } position, { Code: Ldc_i4_1 },
                { Code: Add or Add_ovf }, { LoadsLocal: true } prior, { LoadsLocal: true } offset,
                { Code: Ldelem_i4 }, var input, { LoadsLocal: true } cursor, { Code: Ldelem_i4 },
                { Code: Add or Add_ovf }, { Code: Stelem_i4 }] ||
            dest.Local != prior.Local || position.Local != i || offset.Local != i || cursor.Local != i ||
            source.Argument != input.Argument || f.LocalSlots[dest.Local].Elem != "Int32") return null;

        bool Applicable(State st) => WholeArray(st.Args[source.Argument]) is int src &&
            WholeArray(st.Locals[dest.Local]) is int dst && src != dst &&
            Smt.NullOf(st.Args[source.Argument]).K == false && Smt.NullOf(st.Locals[dest.Local]).K == false;

        Val Generate(LoopFacts facts)
        {
            _hasRollingPrefix = true;
            var head = facts.Head;
            var src = head.Args[source.Argument].Span!;
            var dst = head.Locals[dest.Local].Span!;
            Val index = head.Locals[i];
            Val remaining = CounterFacts(facts, index, src.Length, -1);
            Val Next(Val k) => _s.Binary("bvadd", k, OneIndex);
            Val Sum(Val k) => facts.At(head, dst, k);
            facts.Add(_s.Compare("=", dst.Length, Next(src.Length)));
            facts.Add(_s.Compare("=", Sum(ZeroIndex), ZeroIndex));
            if (f.NoOverflow && SumScale(src) is > 0 and var scale)
            {
                facts.Add(facts.All(ZeroIndex, Next(index), k =>
                {
                    Val limit = _s.Binary("bvmul", _s.Resize(k, 64, false), Smt.Const(scale, 64));
                    Val value = _s.Resize(Sum(k), 64, true);
                    return _s.And(_s.Compare("bvsle", value, limit),
                        _s.Compare("bvsge", value, _s.Binary("bvsub", Smt.Const(0, 64), limit)));
                }));
            }
            facts.Add(facts.All(ZeroIndex, index, k => _s.Compare("=", Sum(Next(k)),
                _s.Binary("bvadd", Sum(k), facts.At(head, src, k)))));
            return remaining;
        }
        return new(Generate, dest.Local, Applicable, LocalDestination: true);
    }

    // Connect one or two running totals to a previously built reference
    // table. Only read-only, forward-branching bodies can use these facts.
    Inference? SumScan(Frame f, Loop loop, int i, List<Instruction> body, List<Instruction> test)
    {
        if (_prefixTables.Count == 0 || test is not [var source, { Code: Ldlen }, { Code: Conv_i4 }] ||
            source.Argument < 0 || f.ArgSlots[source.Argument].Elem != "Int32" ||
            body is not [{ LoadsLocal: true } initial, var input, { LoadsLocal: true } cursor,
                { Code: Ldelem_i4 }, var operation, { StoresLocal: true } update, ..] ||
            initial.Local != update.Local || initial.Local == i || input.Argument != source.Argument ||
            cursor.Local != i || operation.Code is not (Add or Add_ovf or Sub or Sub_ovf)) return null;
        bool subtract = operation.Code is Sub or Sub_ovf;
        int total = initial.Local, second = -1;
        bool minimum = false;
        Instruction? recordCall = null;
        if (subtract)
        {
            if (body is not [.., { LoadsLocal: true } lhs, var array, { LoadsLocal: true } at,
                    { Code: Ldelem_i4 }, { Code: Add or Add_ovf }, { StoresLocal: true } store] ||
                lhs.Local != store.Local || array.Argument != source.Argument || at.Local != i ||
                loop.GuardSlot < 0 && !body.Any(x => x.Code == Ret)) return null;
            second = store.Local;
        }
        else if (body.Count != 6)
        {
            if (body is [_, _, _, _, _, _, { LoadsLocal: true } value1, { LoadsLocal: true } value2,
                { Code: ILOpCode.Call } call, { StoresLocal: true } record] &&
                call.Call is "System.Math::Max(Int32,Int32)Int32" or "System.Math::Min(Int32,Int32)Int32" &&
                value1.Local == total && value2.Local == record.Local)
            {
                RequireFrameworkMember(world.Resolve(f.Method.M, System.Reflection.Metadata.Ecma335.MetadataTokens.EntityHandle(call.Operand)));
                recordCall = call;
                second = record.Local;
                minimum = call.Call.Contains("::Min(");
            }
            else
            {
                if (body is not [_, _, _, _, _, _, { LoadsLocal: true } a, { LoadsLocal: true } b, var branch,
                    { LoadsLocal: true } value, { StoresLocal: true } best] ||
                    branch.Code is not (Ble or Ble_s or Blt or Blt_s or Bge or Bge_s or Bgt or Bgt_s) ||
                    a.Local != total || b.Local != best.Local || value.Local != total) return null;
                second = best.Local;
                minimum = branch.Code is Bge or Bge_s or Bgt or Bgt_s;
            }
        }
        if (second == total || second == i) return null;
        foreach (var x in body)
        {
            if (x.StoresLocal)
            {
                if (x.Local != total && x.Local != second && x.Local != loop.GuardSlot) return null;
            }
            else if (x.Code.IsBranch())
            {
                if (x.Target <= x.Pc || x.Target > loop.Test) return null;
            }
            else if (x != recordCall && !x.LoadsLocal && x.Argument < 0 && IntLiteral(x) == null &&
                x.Code is not (Ldelem_i4 or Add or Add_ovf or Sub or Sub_ovf or Ret or Ceq)) return null;
        }

        loop.Modified.Add((false, total));
        if (second >= 0) loop.Modified.Add((false, second));
        PrefixTable? Model(State st) => UnchangedPrefix(st, st.Args[source.Argument].Span);

        Val Generate(LoopFacts facts)
        {
            _hasRollingPrefix = true;
            var head = facts.Head;
            var model = Model(facts.Entry)!;
            Val n = model.Source.Length, index = head.Locals[i];
            Val remaining = CounterFacts(facts, index, n, -1);
            Val Sum(Val k) => facts.At(head, model.Table, k);
            Val Next(Val k) => _s.Binary("bvadd", k, OneIndex);
            facts.Add(_s.Compare("bvult", n, model.Table.Length));
            facts.Add(_s.Compare("=", head.Locals[subtract ? second : total], Sum(index)));
            if (subtract)
            {
                // Before removing item i, the two sides cover the whole
                // input. Every earlier comparison must have failed.
                Val Right(Val k) => _s.Binary("bvsub", _s.Resize(Sum(n), 64, true), _s.Resize(Sum(k), 64, true));
                facts.Add(_s.Compare("=", _s.Resize(head.Locals[total], 64, true), Right(index)));
                facts.Add(facts.All(ZeroIndex, index, k =>
                    _s.Not(_s.Compare("=", _s.Resize(Sum(k), 64, true), Right(Next(k))))));
            }
            else if (second >= 0)
            {
                // Include the empty prefix. The record must be attained
                // and must cover every boundary visited so far.
                var order = new ScoreOrder(_s, minimum);
                Val best = head.Locals[second], end = Next(index);
                facts.Add(facts.All(ZeroIndex, end, k => order.Covers(best, Sum(k))));
                facts.Add(facts.Any(ZeroIndex, end, k => _s.Compare("=", best, Sum(k))));
            }
            return remaining;
        }
        return new(Generate, Applicable: st => Model(st) != null, ReadOnly: true);
    }
}
