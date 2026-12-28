using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed record Search(Loop Loop, int Low, int High, bool Gap,
        Func<LoopFacts, State, Val, Cond, bool, Cond> Check);

    // Search for a boundary by testing a pivot, then assigning one of
    // two endpoints. Try the same test at the two retained boundaries.
    // The original body must establish these facts and shrink the gap.
    Search? ReadSearch(Frame f, List<Instruction> code)
    {
        if (f.LocalSlots.Length < 3 ||
            f.LocalRegion.Any(r => r >= 0) || f.ArgRegion.Any(r => r >= 0) ||
            ReadOnlyScan(code, x => x.Code is Conv_i8 or Mul or Mul_ovf ||
                x.Code == Call && ReadOnlyArrayScan(f.Method.M, x)) is not { } scan ||
            !WritesOnlyInt32Locals(f, scan.Loop) || WritesMemory(f.Method)) return null;
        var (loop, t, b) = scan;
        bool gap = b == t + 4 && code[t + 2].Code is Sub or Sub_ovf && IntLiteral(code[t + 3]) == 1 &&
            code[b].Code is Bgt or Bgt_s;
        if (!code[t + 1].LoadsLocal || !gap && (b != t + 2 || code[b].Code is not (Blt or Blt_s))) return null;
        int low = code[t + (gap ? 1 : 0)].Local, high = code[t + (gap ? 0 : 1)].Local;
        var body = loop.Body;
        int pivot = body.FindIndex(x => x.StoresLocal), test = body.FindIndex(x => x.Code.IsBranch());
        if (pivot < 0 || test <= pivot + 2 || body[test].Code is not (>= Beq_s and <= Blt_un_s or >= Beq and <= Blt_un))
            return null;
        int mid = body[pivot].Local, target = body.FindIndex(x => x.Pc == body[test].Target);
        if (target <= test || low == high || mid == low || mid == high || loop.Modified.Count != 3) return null;
        var first = body.GetRange(test + 1, target - test - 1).Where(x => x.Code != Nop).ToArray();
        var second = body.Skip(target).Where(x => x.Code != Nop).ToArray();
        if (first.Length != (gap ? 3 : 5) || !first[0].LoadsLocal || first[0].Local != mid ||
            !gap && (IntLiteral(first[1]) != 1 || first[2].Code is not (Add or Add_ovf)) ||
            !first[^2].StoresLocal || first[^2].Local != low || first[^1].Code is not (Br or Br_s) ||
            first[^1].Target != loop.Test || second.Length != 2 || !second[0].LoadsLocal || second[0].Local != mid ||
            !second[1].StoresLocal || second[1].Local != high) return null;

        // Replay only straight-line, read-only scalar expressions. A
        // counting helper suggests a mathematical count. The real call
        // is still interpreted, including its own induction obligations.
        var expression = body.GetRange(pivot + 1, test - pivot - 1);
        int comparison = -1;
        foreach (var x in expression)
        {
            if (x.LoadsLocal && x.Local == mid || x.Argument >= 0 || IntLiteral(x) != null ||
                x.Code is Add or Sub or Add_ovf or Sub_ovf or Ldelem_i4 or Conv_i8 or Mul or Mul_ovf) continue;
            if (x.Code != Call || comparison >= 0) return null;
            var callee = world.Resolve(f.Method.M, MetadataTokens.EntityHandle(x.Operand));
            if (callee.Sig.ParameterTypes is not ["Int32[]", "Int32"] || callee.Def is not { } method) return null;
            var il = method.M.Pe.GetMethodBody(method.M.R.GetMethodDefinition(method.H).RelativeVirtualAddress).GetILReader();
            if (Instructions(new Frame { Method = method, Il = il }, false) is not { } helper ||
                ReadOnlyScan(helper) is not { } count ||
                count.Loop.Body is not [{ Argument: 0 }, { LoadsLocal: true }, { Code: Ldelem_i4 },
                    { Argument: 1 }, var skip, ..] ||
                skip.Code is not (>= Beq_s and <= Blt_un_s or >= Beq and <= Blt_un)) return null;
            comparison = (int)skip.Code;
        }

        Cond Taken(int op, Val a, Val b)
        {
            Cond c = _s.Compare(InstructionSemantics.BranchOperator(op), a, b);
            return InstructionSemantics.NegatesTest(op) ? _s.Not(c) : c;
        }
        Cond Check(LoopFacts facts, State head, Val probe, Cond exempt, bool upper)
        {
            if (exempt.K == true) return Cond.True;
            var path = head.Fork(expression[0].Pc, _s.And(head.Path, _s.Not(exempt)));
            path.Locals[mid] = probe;
            foreach (var x in expression)
            {
                if (x.Code == Call)
                {
                    if (path.Stack is not [var source, { Width: 32 } threshold] || WholeArray(source) == null)
                        throw new Unsupported("an unsupported count predicate in a boundary search");
                    var data = source.Span!;
                    Val Hit(Val k) => _s.FromCond(_s.Not(Taken(comparison, facts.At(head, data, k), threshold)));
                    path.Stack.Clear();
                    path.Stack.Add(CountMatches(path, f, new(data.Length, Hit)));
                    path.Pc = x.End;
                    continue;
                }
                State? next = null;
                Step(f.Method.M, f, path, s => next = s, []);
                if (next == null || next.Pc != x.End) throw new Unsupported("a non-linear search predicate");
                path = next;
            }
            if (path.Stack is not [{ Number: NumberKind.Bits } a, { Number: NumberKind.Bits } b] || a.Width != b.Width)
                throw new Unsupported("an invalid search comparison");
            var taken = Taken((int)body[test].Code, a, b);
            return _s.Or(exempt, upper ? taken : _s.Not(taken));
        }
        return new(loop, low, high, gap, Check);
    }

    Dictionary<int, Loop>? SearchIntervals(Frame f, Val[] args)
    {
        if (Bound != null || !args.Any(v => WholeArray(v) != null && v.Span!.Length.K is not (<= 3)) ||
            Instructions(f, false) is not { } code ||
            ReadSearch(f, code) is not { } search) return null;
        var (loop, low, high, gap, check) = search;
        Val Generate(LoopFacts facts)
        {
            var head = facts.Head;
            Val lo = head.Locals[low], hi = head.Locals[high];
            Val start = facts.Entry.Locals[low], end = facts.Entry.Locals[high];
            facts.Add(_s.Compare("bvsle", start, lo));
            facts.Add(_s.Compare(gap ? "bvslt" : "bvsle", lo, hi));
            facts.Add(_s.Compare("bvsle", hi, end));

            facts.Add(check(facts, head, gap ? lo : _s.Binary("bvsub", lo, OneIndex),
                gap ? Cond.False : _s.Compare("=", lo, start), false));
            facts.Add(check(facts, head, hi, gap ? Cond.False : _s.Compare("=", hi, end), true));
            return _s.Binary("bvsub", _s.Resize(hi, 64, true), _s.Resize(lo, 64, true));
        }
        _retryScanPrefix = true;
        return new() { [loop.Cut] = InferReadOnly(loop, new(Generate, ReadOnly: true)) };
    }

    // A map may store the boundary itself or its distance from the end.
    // Try the same two comparisons for each completed cell. No result
    // summary replaces the actual helper call in the induction step.
    sealed record MappedSearch(Frame Frame, Search Search, int Array, bool Distance);

    MappedSearch? SearchResult(Frame caller, Instruction call)
    {
        var m = caller.Method.M;
        var callee = world.Resolve(m, MetadataTokens.EntityHandle(call.Operand));
        if (callee.HasThis || callee.Sig.ReturnType != "Int32" || callee.Def is not { } method ||
            method.M != m || !DirectHelper(callee) || callee.TypeArgs.Length != 0 ||
            !callee.Sig.ParameterTypes.Contains("Int32[]") ||
            callee.Sig.ParameterTypes.Any(t => t is not ("Int32[]" or "Int32" or "Int64")) ||
            WritesMemory(method)) return null;
        var frame = CreateFrame(method, [], ImmutableDictionary<int, string>.Empty,
            checks: caller.Checks);
        if (Instructions(frame, false) is not { } code || code.Any(x => x.Code == Call) ||
            ReadSearch(frame, code) is not { Gap: false } search) return null;
        var result = code.SkipWhile(x => x.Pc < search.Loop.Exit).ToArray();
        bool distance = result is [{ Argument: >= 0 }, { Code: Ldlen }, { Code: Conv_i4 },
            { LoadsLocal: true }, { Code: Sub or Sub_ovf }, { Code: Ret }];
        if (!distance && result is not [{ LoadsLocal: true }, { Code: Ret }]) return null;
        int array = distance ? result[0].Argument : callee.Sig.ParameterTypes.IndexOf("Int32[]");
        if (result[distance ? 3 : 0].Local != search.Low || callee.Sig.ParameterTypes[array] != "Int32[]") return null;
        return new(frame, search, array, distance);
    }

    Cond MappedBoundary(LoopFacts facts, MappedSearch map, State path, Val cell)
    {
        if (path.Stack.Count != map.Frame.ArgSlots.Length || WholeArray(path.Stack[map.Array]) == null)
            throw new Unsupported("an unsupported boundary map input");
        path.Args = path.Stack.ToArray();
        path.Stack.Clear();
        path.Locals = new Val[map.Frame.LocalSlots.Length];
        Val length = path.Args[map.Array].Span!.Length;
        Val index = map.Distance ? _s.Binary("bvsub", length, cell) : cell;
        Cond bounds = _s.Compare("bvule", index, length);
        path.Path = _s.And(path.Path, bounds);
        Cond left = map.Search.Check(facts, path, _s.Binary("bvsub", index, OneIndex),
            _s.Compare("=", index, ZeroIndex), false);
        Cond right = map.Search.Check(facts, path, index, _s.Compare("=", index, length), true);
        return _s.And(bounds, _s.And(left, right));
    }
}
