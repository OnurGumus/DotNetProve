using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    // F# can inline both Array functions. Match the actual control flow,
    // including the induction update. Evaluate the predicate with Step,
    // exactly as in the surrounding method. Unrecognized loops keep their
    // normal bounded execution.
    sealed record Scan(int Start, int Success, int Failure, int Index, int Found = -1,
        Instruction? Array = null, int Exit = -1)
    {
        public int[] Temps { get; init; } = [];
    }

    Dictionary<int, Scan>? PredicateScans(Frame f, List<Instruction> code)
    {
        Dictionary<int, Scan>? scans = null;
        foreach (var back in code.Where(x => ControlFlow.ScanBackEdge((int)x.Code, x.Pc, x.Target)))
        {
            var loop = code.Where(x => x.Pc >= back.Target && x.Pc < back.Pc && x.Code != ILOpCode.Nop).ToList();
            // The compiler can put the test before or after the body.
            // Rotate the latter so both have the same test and update.
            bool bottom = back.Code is ILOpCode.Brtrue or ILOpCode.Brtrue_s;
            if (bottom && loop.Count >= 16)
                loop = [.. loop.TakeLast(10), back, .. loop.SkipLast(10)];
            Scan? scan = bottom ? ExistsScan() : ForAllScan() ?? ExistsScan();
            if (scan is null) continue;
            // No side effects or loop-carried state in the predicate. All
            // paths must move forward to one of the two known continuations.
            var body = loop.Where(x => scan.Start <= x.Pc && x.Pc < scan.Success).ToList();
            var temps = new List<int>();
            bool allowed = true;
            for (int j = 0; j < body.Count; j++)
            {
                var x = body[j];
                if (x.StoresLocal)
                {
                    int t = x.Local;
                    if (ControlFlow.OverwritesScan(t, scan.Found, scan.Index, scan.Array?.Local ?? -1)
                        || !ArrayTemporary(f, code, body, j))
                        allowed = false;
                    temps.Add(t);
                }
                else if (!ReadsTemporary(body, j, temps) && !RowRead(f.Method.M, x) && !ReadsField(body, j)
                    && CallbackCall(f.Method.M, x) == CallbackEffect.Unknown &&
                    (x.Code == ILOpCode.Call
                        ? !DecimalComparison(world.Resolve(f.Method.M, MetadataTokens.EntityHandle(x.Operand)))
                        : x.Code is ILOpCode.Newobj or ILOpCode.Ldftn
                            || !PureAnnotation(f.Method.M, x)
                            || x.Code.IsBranch() && ControlFlow.InvalidContinuation(x.Pc, x.Target, scan.Success, scan.Failure)))
                    allowed = false;
            }
            if (!allowed) continue;
            scan = scan with { Temps = temps.ToArray() };
            (scans ??= new())[bottom ? loop[0].Pc : back.Target] = scan;

            // Array.forall helper: if i >= len return true; if predicate
            // fails return false; otherwise tail-call with only i changed.
            Scan? ForAllScan()
            {
                int n = f.ArgSlots.Length, update = loop.Count - 2 * n - 2;
                if (back.Target != 0 || n < 3 || update <= 5
                    || !MethodName(f.Method.Key).StartsWith("loop@", StringComparison.Ordinal)
                    || !f.Method.M.HasAttribute(f.Method.H, "CompilerGeneratedAttribute")
                    || f.ArgRegion.Any(x => x >= 0) || f.ArgSlots[^1] != ScalarSlot("Int32") || f.ArgSlots[^2] != ScalarSlot("Int32")
                    || loop[0].Argument != n - 1 || loop[1].Argument != n - 2
                    || loop[2].Code is not (ILOpCode.Blt or ILOpCode.Blt_s) || loop[2].Target != loop[5].Pc
                    || loop[3].Code != ILOpCode.Ldc_i4_1 || loop[4].Code != ILOpCode.Ret
                    || loop[update + n].Code != ILOpCode.Ldc_i4_1 || loop[update + n + 1].Code != ILOpCode.Add
                    || code.Count < 3 || code[^3] != back || code[^2].Code != ILOpCode.Ldc_i4_0 || code[^1].Code != ILOpCode.Ret)
                    return null;
                for (int i = 0; i < n; i++)
                    if (loop[update + i].Argument != i || loop[^(i + 1)].Code is not (ILOpCode.Starg or ILOpCode.Starg_s)
                        || loop[^(i + 1)].Operand != i)
                        return null;
                return new(loop[5].Pc, loop[update].Pc, back.End, n - 1);
            }

            // Array.exists: while !found && i < a.Length do
            //     found <- predicate a[i]; i <- i + 1
            Scan? ExistsScan()
            {
                if (loop.Count < 17 || !loop[0].LoadsLocal || !loop[3].LoadsLocal) return null;
                int found = loop[0].Local, index = loop[3].Local;
                if (found == index || f.LocalRegion[index] >= 0 || f.LocalRegion[found] >= 0
                    || f.LocalSlots[index] != ScalarSlot("Int32") || f.LocalSlots[found].Type != "Boolean"
                    || loop[1].Code is not (ILOpCode.Brfalse or ILOpCode.Brfalse_s) || loop[1].Target != loop[3].Pc
                    || loop[2].Code is not (ILOpCode.Br or ILOpCode.Br_s) || loop[2].Target != loop[9].Pc
                    || loop[4].Argument < 0 && !loop[4].LoadsLocal
                    || loop[5].Code != ILOpCode.Ldlen || loop[6].Code != ILOpCode.Conv_i4 || loop[7].Code != ILOpCode.Clt
                    || loop[8].Code is not (ILOpCode.Br or ILOpCode.Br_s) || loop[8].Target != loop[10].Pc
                    || loop[9].Code != ILOpCode.Ldc_i4_0
                    || !bottom && (loop[10].Code is not (ILOpCode.Brfalse or ILOpCode.Brfalse_s) || loop[10].Target != back.End)
                    || !loop[^4].LoadsLocal || loop[^4].Local != index || loop[^3].Code != ILOpCode.Ldc_i4_1
                    || loop[^2].Code != ILOpCode.Add || !loop[^1].StoresLocal || loop[^1].Local != index)
                    return null;
                if (loop[^5].StoresLocal && loop[^5].Local == found)
                    return new(loop[11].Pc, loop[^5].Pc, -1, index, found, loop[4], back.End);

                // Hand-written F# "if predicate then found <- true". On the
                // false edge the flag stays false. Both edges must reach
                // exactly the same increment, allowing only intervening nops.
                if (loop.Count < 20 || loop[^7].Code != ILOpCode.Ldc_i4_1
                    || !loop[^6].StoresLocal || loop[^6].Local != found
                    || loop[^5].Code is not (ILOpCode.Br or ILOpCode.Br_s) || loop[^5].Target != loop[^4].Pc
                    || !loop[^8].Code.IsBranch() || loop[^8].Code is ILOpCode.Br or ILOpCode.Br_s
                    || loop[^8].Target < loop[^5].End || loop[^8].Target > loop[^4].Pc)
                    return null;
                return new(loop[11].Pc, loop[^6].Pc, loop[^8].Target, index, found, loop[4], back.End);
            }
        }
        return scans;
    }

    bool RunScan(Scan scan, Frame f, State st, Action<State> add, List<Return> rets)
    {
        bool exists = scan.Found >= 0;
        Val lo, hi;
        if (exists)
        {
            if (st.Locals[scan.Found].K != 0 || st.Locals[scan.Index].K != 0) return false;
            var a = scan.Array!.Argument >= 0 ? st.Args[scan.Array.Argument] : st.Locals[scan.Array!.Local];
            if (WholeArray(a) is null) return false;
            NumericGuard(st, _s.Not(Smt.NullOf(a)), "reads the length of null", f, scan.Array.Pc);
            lo = st.Locals[scan.Index];
            hi = ReadArrayLength(st, a, f, scan.Array.Pc);
            if (st.Path.K == false) return true;
        }
        else
        {
            lo = st.Args[^1];
            hi = st.Args[^2];
        }
        List<ArrayUse>? reads = st.FreshArrays.Count >= 2 ? [] : null;
        var result = Quantify(lo, hi, st, f, exists, true, (i, range) =>
        {
            var body = st.Fork(scan.Start, range);
            body.LoopReads = reads;
            body.Stack.Clear();
            (exists ? body.Locals : body.Args)[scan.Index] = i;
            Cond yes = Cond.False;
            var pending = new Stack<State>();
            pending.Push(body);
            while (pending.TryPop(out var path))
            {
                if (path.Path.K == false || path.Pc == scan.Failure) continue;
                if (path.Pc == scan.Success)
                {
                    if (path.Stack.Count != (exists ? 1 : 0))
                        throw new Unsupported("unexpected stack in an array predicate");
                    if (exists)
                    {
                        Val flag = path.Stack[0];
                        // A raw Boolean array may contain bytes other than
                        // zero and one. Don't silently normalize a stored flag.
                        if (flag.Bool is null)
                            Oblige(path, _s.Compare("bvule", flag, Smt.Const(1, 32)),
                                "array predicate result is outside 0 or 1", f.Method, path.Pc);
                        yes = _s.Or(yes, _s.And(path.Path, _s.NonZero(flag)));
                    }
                    else
                        yes = _s.Or(yes, path.Path);
                    continue;
                }
                if (path.Pc < scan.Start || path.Pc >= scan.Success)
                    throw new Unsupported("a jump out of an array predicate");
                Step(f.Method.M, f, path, pending.Push, []);
            }
            return yes;
        }, reads);
        if (exists)
        {
            st.Locals[scan.Found] = _s.FromCond(result);
            // The compiler discards the index. Never assume it reached
            // Length on a short-circuit exit if later IL actually reads it.
            st.Locals[scan.Index] = _s.Fresh($"scanIndex{_forAlls}", 32);
            foreach (int t in scan.Temps)
            {
                if (f.LocalRegion[t] >= 0) continue;
                Slot slot = f.LocalSlots[t];
                st.Locals[t] = slot.Kind == 'r' ? DeadTemporary()
                    : _s.Resize(FreshScalar($"scanTemp{_forAlls}_{t}", slot), slot.StackWidth, slot.Signed);
            }
            st.Pc = scan.Exit;
            add(st);
        }
        else
            rets.Add(new(st.Path, _s.FromCond(result), st.Mem));
        return true;
    }
}
