using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    enum AggregateOp { Min, Max, SumConverted, SumDouble, DoubleExtremum }
    sealed record KeyLoop(int Best, int Temp, int Start, int Store, int? Literal);
    sealed record AggregateLoop(AggregateOp Op, Instruction Source, int Best, int Temp, int Index, int Tail, int Exit,
        KeyLoop? Key);

    // Match the full update and both jumps around it. In particular the
    // signed comparison must select the very element just read. Leave the
    // empty check, seed and final division to the ordinary interpreter.
    Dictionary<int, AggregateLoop>? AggregateLoops(Frame f, List<Instruction> code)
    {
        Dictionary<int, AggregateLoop>? loops = null;
        static bool Load(Instruction x, int t) => x.LoadsLocal && x.Local == t;
        static bool Store(Instruction x, int t) => x.StoresLocal && x.Local == t;
        bool Scalar(int t, string type) => t >= 0 && f.LocalRegion[t] < 0 && f.LocalSlots[t] == ScalarSlot(type);
        bool Getter(Instruction x, string name) => x.Code == ILOpCode.Call
            && world.Resolve(f.Method.M, MetadataTokens.EntityHandle(x.Operand)) is { } c
            && FSharpMember(c) && ListRead(c) && c.Sig.ParameterTypes.Length == 0 && Short(c.Key) == ListType + "::get_" + name;
        static bool Increment(List<Instruction> body, int j, int t) =>
            Load(body[j], t) && body[j + 1].Code == ILOpCode.Ldc_i4_1 && body[j + 2].Code == ILOpCode.Add && Store(body[j + 3], t);

        for (int k = 0; k < code.Count; k++)
        {
            var back = code[k];
            bool list = back.Code is ILOpCode.Brtrue or ILOpCode.Brtrue_s;
            if (back.Target >= back.Pc || !list && back.Code is not (ILOpCode.Blt or ILOpCode.Blt_s)) continue;
            int start = code.FindIndex(x => x.Pc == back.Target);
            int entry = start - (list ? 4 : 1);
            if (entry < 0 || k - start < 13 || code[start - 1].Code is not (ILOpCode.Br or ILOpCode.Br_s)
                || code[start - 1].Target != code[k - (list ? 1 : 4)].Pc) continue;
            var body = code.GetRange(start, k - start);
            Instruction source;
            int index = -1, tail = -1;
            if (list)
            {
                source = code[entry];
                int cursor = source.Local;
                tail = code[entry + 2].Local;
                if (!source.LoadsLocal || !Getter(code[entry + 1], "TailOrNull") || !code[entry + 2].StoresLocal
                    || cursor == tail || f.LocalRegion[cursor] >= 0 || f.LocalRegion[tail] >= 0
                    || f.LocalSlots[cursor].Type != ListType + "<Int32>" || f.LocalSlots[tail] != f.LocalSlots[cursor]
                    || !Load(body[0], cursor) || !Getter(body[1], "HeadOrDefault")
                    || !Load(body[^6], tail) || !Store(body[^5], cursor) || !Load(body[^4], cursor)
                    || !Getter(body[^3], "TailOrNull") || !Store(body[^2], tail) || !Load(body[^1], tail)) continue;
            }
            else
            {
                source = body[^3];
                index = body[^4].Local;
                if (!body[^4].LoadsLocal || !Scalar(index, "Int32") || !Increment(body, body.Count - 8, index)
                    || source.Argument < 0 && (!source.LoadsLocal || f.LocalRegion[source.Local] >= 0)
                    || body[^2].Code != ILOpCode.Ldlen || body[^1].Code != ILOpCode.Conv_i4) continue;
            }

            bool ArrayRead(int j, ILOpCode element) => (source.LoadsLocal ? Load(body[j], source.Local) : body[j].Argument == source.Argument)
                && Load(body[j + 1], index) && body[j + 2].Code == element;
            int t = list ? 2 : 3;
            int temp = body[t].Local, best;
            AggregateOp op;
            KeyLoop? projection = null;
            // The two nops bracket the branch that skips the assignment.
            // MinBy/MaxBy update two locals, possibly in either order.
            int end = body.Count - (list ? 6 : 8);
            if (!list && end == 13 && ArrayRead(0, ILOpCode.Ldelem_r8))
            {
                // Floating-point comparisons cannot throw. Do not impose
                // integer ordering on NaN or pick a sign for tied zeros.
                best = body[5].Local;
                if (!Store(body[3], temp) || !Scalar(temp, "Double") || !Load(body[4], temp)
                    || !Load(body[5], best) || !Scalar(best, "Double")
                    || body[6].Code is not (ILOpCode.Clt or ILOpCode.Cgt)
                    || body[7].Code is not (ILOpCode.Brfalse or ILOpCode.Brfalse_s) || body[7].Target != body[12].Pc
                    || !Load(body[8], temp) || !Store(body[9], best) || body[10].Code != ILOpCode.Nop
                    || body[11].Code is not (ILOpCode.Br or ILOpCode.Br_s) || body[11].Target != body[13].Pc
                    || body[12].Code != ILOpCode.Nop) continue;
                op = AggregateOp.DoubleExtremum;
            }
            else if (body[end - 1].Code == ILOpCode.Nop)
            {
                if (!list && !ArrayRead(0, ILOpCode.Ldelem_i4) || !body[t].StoresLocal || !Scalar(temp, "Int32")
                    || body[end - 3].Code != ILOpCode.Nop || body[end - 2].Code is not (ILOpCode.Br or ILOpCode.Br_s)
                    || body[end - 2].Target != body[end].Pc) continue;
                bool by = end != t + 9;
                int test = end - (by ? 10 : 8);
                if (test <= t || !body[test + 1].LoadsLocal
                    || body[test + 2].Code is not (ILOpCode.Bge_s or ILOpCode.Bge or ILOpCode.Ble_s or ILOpCode.Ble)
                    || body[test + 2].Target != body[end - 1].Pc) continue;
                op = body[test + 2].Code is ILOpCode.Bge_s or ILOpCode.Bge ? AggregateOp.Min : AggregateOp.Max;
                int? literal = by && test == t + 1 ? IntLiteral(body[test]) : null;
                int key = body[test].Local, bestKey = body[test + 1].Local;
                if (!Scalar(bestKey, "Int32") || literal == null && (!body[test].LoadsLocal || !Scalar(key, "Int32"))) continue;
                int update = test + 3;
                if (by)
                {
                    // id reuses the element. A constant key repeats the same
                    // literal at the test and store, with no key temporary.
                    if (test == t + 1 ? literal == null && key != temp :
                        key == temp || !Store(body[test - 1], key) || test < t + 3 ||
                        !body.GetRange(t + 1, test - t - 2).All(x => Load(x, temp) || IntLiteral(x) != null
                            || x.Code is >= ILOpCode.Add and <= ILOpCode.Not || IlRules.CheckedArithmetic((int)x.Code)
                            || IntegerAbs(f.Method.M, x))) continue;
                    int keyStore = Store(body[update + 1], bestKey) ? update : update + 2;
                    if (!Store(body[keyStore + 1], bestKey)) continue;
                    if (literal != null ? IntLiteral(body[keyStore]) != literal : !Load(body[keyStore], key)) continue;
                    if (keyStore == update) update += 2;
                    projection = new(bestKey, key, body[t + 1].Pc, body[test - 1].Pc, literal);
                }
                else if (key != temp) continue;
                best = body[update + 1].Local;
                if (!Load(body[update], temp) || !body[update + 1].StoresLocal || !Scalar(best, "Int32")) continue;
                if (by && (bestKey == best || bestKey == index || bestKey == temp || bestKey == key
                    || key == best || literal == null && key == index) || !by && bestKey != best) continue;
            }
            else
            {
                op = AggregateOp.SumConverted;
                best = body[list ? 3 : 0].Local;
                if (!Scalar(best, "Double") || !Load(body[list ? 3 : 0], best)) continue;
                if (list)
                {
                    index = body[8].Local;
                    if (body.Count != 18 || !body[2].StoresLocal || !Scalar(temp, "Int32") || !Load(body[4], temp)
                        || body[5].Code != ILOpCode.Conv_r8 || body[6].Code != ILOpCode.Add || !Store(body[7], best)
                        || !Scalar(index, "Int32") || !Increment(body, 8, index)) continue;
                }
                else
                {
                    temp = -1;
                    if (body[^10].Code != ILOpCode.Add || !Store(body[^9], best)) continue;
                    if (body.Count == 14 && ArrayRead(1, ILOpCode.Ldelem_r8)) op = AggregateOp.SumDouble;
                    else if (body.Count != 15 || !ArrayRead(1, ILOpCode.Ldelem_i4) || body[4].Code != ILOpCode.Conv_r8) continue;
                }
            }
            if (best == temp || best == index || temp >= 0 && temp == index) continue;
            (loops ??= new())[code[entry].Pc] = new(op, source, best, temp, index, tail, back.End, projection);
        }
        return loops;
    }

    bool IntegerAbs(Module m, Instruction x) => x.Code == ILOpCode.Call
        && world.Resolve(m, MetadataTokens.EntityHandle(x.Operand)) is { } c
        && ScalarLayout.AbsoluteInteger(c.Key, c.ReferencedAssembly ?? "");

    // Check keys in order. A failing key prevents every later evaluation
    // and the return from the aggregate. Lift the same expression over the
    // index so selecting the winner never runs a second copy of its checks.
    Func<Val, Val> LoopKeys(State st, Frame f, AggregateLoop loop, KeyLoop key, ListV items, Val lo)
    {
        if (key.Temp == loop.Temp) return items.At;
        Val projected = ZeroIndex;
        string name = $"key_{_forAlls}";
        Quantify(lo, items.Length, st, f, false, false, (i, path) =>
        {
            var body = st.Fork(key.Start, path);
            body.Stack.Clear();
            body.Locals[loop.Temp] = items.At(i);
            projected = ReductionStep(f, st, body, key.Store, ScalarSlot("Int32"), ZeroIndex);
            return Cond.True;
        }, filter: true, lift: (q, atIndex) =>
            _s.Defs.Append($"(define-fun {name} (({q} (_ BitVec 32))) (_ BitVec 32) {atIndex(projected.Smt)})\n"));
        return index => _s.Name($"({name} {index})", 32);
    }

    bool RunAggregate(AggregateLoop loop, Frame f, State st, Action<State> add)
    {
        bool list = loop.Tail >= 0, sum = loop.Op is AggregateOp.SumDouble or AggregateOp.SumConverted;
        if (loop.Index >= 0 && st.Locals[loop.Index].K != (sum ? 0UL : 1UL)) return false;
        var load = loop.Source;
        Val source = load.Argument >= 0 ? st.Args[load.Argument] : st.Locals[load.Local];
        ListV items;
        if (list) items = Indexed(source.List);
        else
        {
            string element = loop.Op is AggregateOp.SumDouble or AggregateOp.DoubleExtremum ? "Double" : "Int32";
            if (WholeArray(source) is not int r || _regions[r].ArrayOf != ArrayElem(element)) return false;
            Slot slot = ScalarSlot(element);
            items = new(source.Span!.Length, i => ReadScalar(ElementOf(st, source.Span, i), slot));
        }
        if (_indices.Count != 0) throw new Unsupported("an aggregate loop inside a quantified predicate");
        // The floating-point summary loses the numeric result. Preserve
        // ordinary execution whenever the loop fits, including lengths
        // bounded by a precondition. Reserve one visit for the exit test.
        bool floating = sum || loop.Op == AggregateOp.DoubleExtremum;
        int limit = floating ? Limit - 1 : ExactItems;
        if (!Feasible(_s.And(st.Path, _s.Compare("bvult", Smt.Const((ulong)limit, 32), items.Length)))) return false;
        NumericGuard(st, _s.Not(Smt.NullOf(source)), "reads a null collection", f, st.Pc, "System.NullReferenceException");
        if (st.Path.K == false) return true;
        if (!list) ReadArrayLength(st, source, f, st.Pc);
        Val lo = list || sum ? ZeroIndex : OneIndex;
        Val n = items.Length;
        Cond runs = _s.Compare("bvult", lo, n);
        Val seed = st.Locals[loop.Best];
        if (floating)
        {
            Val? singleton = sum ? FloatArithmetic("bvadd", seed, ToFloat(items.At(ZeroIndex), 64)) : null;
            st.Locals[loop.Best] = _s.Ite(runs, AggregateValue(ScalarSlot("Double"), n, singleton), seed);
        }
        else if (loop.Key is { Literal: int literal } constant)
        {
            // All suffix keys tie. Only the first can improve the seed.
            Val k = Smt.Const(unchecked((uint)literal), 32);
            Val old = st.Locals[constant.Best];
            Cond better = _s.And(runs, _s.Compare(loop.Op == AggregateOp.Min ? "bvslt" : "bvsgt", k, old));
            st.Locals[loop.Best] = _s.Ite(better, items.At(lo), seed);
            st.Locals[constant.Best] = _s.Ite(better, k, old);
        }
        else if (loop.Key is { } key)
        {
            if (key.Temp != loop.Temp && TracksExceptions(f, st.Pc))
                throw new Unsupported("exception handling inside a key projection");
            var project = LoopKeys(st, f, loop, key, items, lo);
            (st.Locals[loop.Best], st.Locals[key.Best]) = Extremum(st, f, items, lo,
                seed, loop.Op == AggregateOp.Min, st.Locals[key.Best], project);
            if (key.Temp != loop.Temp)
                st.Locals[key.Temp] = _s.Ite(runs, project(_s.Binary("bvsub", n, OneIndex)),
                    st.Locals[key.Temp]);
        }
        else st.Locals[loop.Best] = Extremum(st, f, items, lo, seed, loop.Op == AggregateOp.Min).Value;
        if (loop.Temp >= 0)
            st.Locals[loop.Temp] = _s.Ite(runs, items.At(_s.Binary("bvsub", n, OneIndex)), st.Locals[loop.Temp]);
        if (loop.Index >= 0) st.Locals[loop.Index] = _s.Ite(runs, n, lo);
        if (list)
        {
            st.Locals[load.Local] = ListValue(new(ZeroIndex, items.At));
            st.Locals[loop.Tail] = NullLiteral;
        }
        st.Pc = loop.Exit;
        add(st);
        return true;
    }
}
