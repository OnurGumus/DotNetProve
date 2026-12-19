using System.Reflection.Metadata;

sealed partial class Proof
{
    sealed record DedupScan(int Array, int Read, int Write, Val? Key);

    Dictionary<int, Loop>? DedupLoops(Frame f, Val[] args)
    {
        if (_prefixPredicates.Count == 0 || f.LocalSlots.Length != 2 || f.LocalSlots.Any(s => s != ScalarSlot("Int32")) ||
            !args.Any(a => a.Span is { ElemBytes: 4 }) ||
            Instructions(f, annotated: false) is not { Count: >= 25 } code) return null;

        // Optimized C# compaction: write = 1; for (read = 1; read < a.Length; read++) ...
        int write = code[1].Local, read = code[3].Local;
        if (code[0].Code != ILOpCode.Ldc_i4_1 || !code[1].StoresLocal || code[2].Code != ILOpCode.Ldc_i4_1 ||
            !code[3].StoresLocal || write == read || code[4].Code is not (ILOpCode.Br or ILOpCode.Br_s)) return null;
        int t = code.FindIndex(x => x.Pc == code[4].Target);
        if (t < 19 || t + 5 >= code.Count) return null;
        int a = code[t + 1].Argument;
        if ((uint)a >= args.Length || args[a].Span is not { ElemBytes: 4 } array || WholeArray(args[a]) == null ||
            f.ArgRegion[a] >= 0 || f.LocalRegion.Any(r => r >= 0) ||
            !code[t].LoadsLocal || code[t].Local != read || code[t + 2].Code != ILOpCode.Ldlen ||
            code[t + 3].Code != ILOpCode.Conv_i4 || code[t + 4].Code is not (ILOpCode.Blt or ILOpCode.Blt_s) ||
            code[t + 4].Target != code[5].Pc || !code[t - 4].LoadsLocal || code[t - 4].Local != read ||
            code[t - 3].Code != ILOpCode.Ldc_i4_1 || code[t - 2].Code is not (ILOpCode.Add or ILOpCode.Add_ovf) ||
            !code[t - 1].StoresLocal || code[t - 1].Local != read || code.Skip(t + 5).Any(x => x.Code.IsBranch())) return null;

        var body = code.GetRange(5, t - 5);
        if (body.Count(x => x.Code == ILOpCode.Stelem_i4) != 1 ||
            body.Count(x => x.Code == ILOpCode.Ldelem_i4) != 3 ||
            body.Count(x => x.Code.IsBranch()) != 1 ||
            !body.Any(x => x.StoresLocal && x.Local == write)) return null;
        if (!ArrayLoopBody(body, code[t].Pc)) return null;
        var hints = Prefixes().Where(p => p.Region == array.Mem).ToList();
        if (!hints.Any(p => p.Cutoff == null && p.Key == null)) return null;
        var scan = new DedupScan(a, read, write, hints.FirstOrDefault(p => p.Key != null)?.Key);
        var loop = new Loop(code[5].Pc, code[4], code[t].Pc, code[t + 4].End, -1)
        {
            Inferred = new(facts => DedupFacts(scan, facts), a)
        };
        loop.Body.AddRange(body);
        loop.Modified.Add((false, read));
        loop.Modified.Add((false, write));
        return new() { [loop.Cut] = loop };
    }

    Val DedupFacts(DedupScan scan, LoopFacts facts)
    {
        State head = facts.Head, entry = facts.Entry;
        var array = head.Args[scan.Array].Span!;
        Val read = head.Locals[scan.Read], write = head.Locals[scan.Write];
        Val zero = Smt.Const(0, 32), one = Smt.Const(1, 32);
        Cond Eq(Val x, Val y) => _s.Compare("=", x, y);
        Val Prev(Val k) => _s.Binary("bvsub", k, one);
        Val At(State state, Val k) => facts.At(state, array, k);

        facts.Add(_s.And(_s.Compare("bvule", read, array.Length), _s.And(_s.Compare("bvule", write, read), _s.NonZero(write))));
        facts.Add(facts.All(Prev(read), array.Length, k => Eq(At(head, k), At(entry, k))));
        facts.Add(Eq(At(head, Prev(write)), At(entry, Prev(read))));
        facts.Add(facts.All(zero, write, k => _s.Or(Eq(k, zero), _s.Compare("bvslt", At(head, Prev(k)), At(head, k)))));
        // The prefix represents exactly the values seen so far. Carry an
        // arbitrary membership query through the loop, including duplicates.
        if (scan.Key is { } key)
        {
            Cond Absent(State state, Val hi) => facts.All(zero, hi, k => _s.Not(Eq(At(state, k), key)));
            facts.Add(Eq(_s.FromCond(Absent(entry, read)), _s.FromCond(Absent(head, write))));
        }
        return _s.Resize(_s.Binary("bvsub", array.Length, read), 64, true);
    }
}
