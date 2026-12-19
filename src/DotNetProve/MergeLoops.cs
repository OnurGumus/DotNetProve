using System.Reflection.Metadata;

sealed partial class Proof
{
    sealed record MergeScan(int Left, int Right, int I, int J, Prefix A, Prefix B);

    Dictionary<int, Loop>? MergeLoops(Frame f, Val[] args)
    {
        if (_prefixPredicates.Count < 2 || f.LocalSlots.Length < 2 || f.LocalSlots.Any(s => s != ScalarSlot("Int32")) ||
            args.Count(a => a.Span is { ElemBytes: 4 }) != 2 ||
            Instructions(f, annotated: false) is not { Count: >= 16 } code) return null;

        // i = m; j = n; while (j > 0) { ... }. The only back edge is
        // the test. Allow forward branches, including jumps to the test.
        int m = code[0].Argument, n = code[2].Argument, i = code[1].Local, j = code[3].Local;
        if ((uint)m >= args.Length || (uint)n >= args.Length || args[m].Width != 32 || args[n].Width != 32 ||
            !code[1].StoresLocal || !code[3].StoresLocal || i == j ||
            code[4].Code is not (ILOpCode.Br or ILOpCode.Br_s) || code[4].Target != code[^4].Pc ||
            !code[^4].LoadsLocal || code[^4].Local != j || code[^3].Code != ILOpCode.Ldc_i4_0 ||
            code[^2].Code is not (ILOpCode.Bgt or ILOpCode.Bgt_s) || code[^2].Target != code[5].Pc ||
            code[^1].Code != ILOpCode.Ret) return null;

        var body = code.GetRange(5, code.Count - 9);
        var arrays = body.Select(x => x.Argument).Where(a => (uint)a < args.Length && WholeArray(args[a]) != null).Distinct().ToArray();
        if (arrays.Length != 2 || arrays.Any(a => args[a].Span!.ElemBytes != 4) ||
            body.Count(x => x.Code == ILOpCode.Stelem_i4) != 2 ||
            !body[0].LoadsLocal || body[0].Local != i || !body[1].LoadsLocal || body[1].Local != j ||
            body[2].Code is not (ILOpCode.Add or ILOpCode.Add_ovf) || body[3].Code != ILOpCode.Ldc_i4_1 ||
            body[4].Code is not (ILOpCode.Sub or ILOpCode.Sub_ovf)) return null;
        if (!ArrayLoopBody(body, code[^4].Pc)) return null;
        var hints = Prefixes().Where(x => x.Key == null).ToList();
        int left = arrays[0], right = arrays[1];
        var a = hints.FirstOrDefault(x => x.Region == args[left].Span!.Mem && x.End.Smt == args[m].Smt);
        var b = hints.FirstOrDefault(x => x.Region == args[right].Span!.Mem && x.End.Smt == args[n].Smt &&
            x.Cutoff?.Smt == a?.Cutoff?.Smt);
        if (a == null || b == null) return null;
        var scan = new MergeScan(left, right, i, j, a, b);
        var loop = new Loop(code[5].Pc, code[4], code[^4].Pc, code[^2].End, -1)
        {
            Inferred = new(facts => MergeFacts(scan, facts), left)
        };
        loop.Body.AddRange(body);
        foreach (var x in body.Where(x => x.StoresLocal)) loop.Modified.Add((false, x.Local));
        return new() { [loop.Cut] = loop };
    }

    Val MergeFacts(MergeScan scan, LoopFacts facts)
    {
        State head = facts.Head, entry = facts.Entry;
        var left = head.Args[scan.Left].Span!;
        var right = head.Args[scan.Right].Span!;
        Val i = head.Locals[scan.I], j = head.Locals[scan.J], zero = Smt.Const(0, 32), one = Smt.Const(1, 32);
        Val total = _s.Binary("bvadd", i, j);
        Cond Le(Val x, Val y) => _s.Compare("bvsle", x, y);
        Cond Eq(Val x, Val y) => _s.Compare("=", x, y);
        Val Prev(Val k) => _s.Binary("bvsub", k, one);
        Val At(SpanV array, Val k) => facts.At(head, array, k);

        facts.Add(_s.And(Le(zero, i), Le(i, scan.A.End)));
        facts.Add(_s.And(Le(zero, j), Le(j, scan.B.End)));
        // When the inputs coincide the write frame alone cannot protect
        // the second input. Check equality with its entry contents instead.
        if (left.Mem == right.Mem)
            facts.Add(facts.All(zero, right.Length, k => Eq(At(right, k), ElementOf(entry, right, k))));
        else if (scan.A.Cutoff is { } x)
        {
            Val a = scan.A.Count!, b = scan.B.Count!, sum = _s.Binary("bvadd", a, b);
            Cond Partition(Val k, Val cut) => Eq(_s.FromCond(Le(At(left, k), x)), _s.FromCond(_s.Compare("bvslt", k, cut)));
            // Until both high parts are exhausted, neither low part shrinks.
            facts.Add(_s.Or(_s.And(Le(a, i), Le(b, j)), _s.And(Le(i, a), Le(j, b))));
            facts.Add(facts.All(zero, i, k => Partition(k, a)));
            facts.Add(facts.All(total, left.Length, k => Partition(k, sum)));
        }
        else
        {
            Cond BelowSuffix(SpanV input, Val end) => _s.Or(Eq(end, zero), _s.Or(Eq(total, left.Length),
                Le(At(input, Prev(end)), At(left, total))));
            facts.Add(facts.All(zero, i, k => _s.Or(Eq(k, zero), Le(At(left, Prev(k)), At(left, k)))));
            facts.Add(facts.All(total, left.Length, k => _s.Or(Eq(k, Prev(left.Length)),
                Le(At(left, k), At(left, _s.Binary("bvadd", k, one))))));
            facts.Add(BelowSuffix(left, i));
            facts.Add(BelowSuffix(right, j));
        }
        return _s.Resize(total, 64, true);
    }
}
