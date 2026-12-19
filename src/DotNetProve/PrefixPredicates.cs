using System.Reflection.Metadata;

sealed partial class Proof
{
    // Hints from the caller's quantified prefixes. A syntactic match only
    // selects a candidate. In particular, a predicate need not have been
    // assumed, so its use must still pass the initiation check.
    readonly List<(Val End, DelegateV Predicate)> _prefixPredicates = new();
    sealed record Prefix(int Region, Val End, Val? Cutoff = null, Val? Count = null, Val? Key = null);

    IEnumerable<Prefix> Prefixes()
    {
        foreach (var (end, d) in _prefixPredicates)
        {
            var m = d.Fn.M;
            var md = m.R.GetMethodDefinition(d.Fn.H);
            if (md.RelativeVirtualAddress == 0) continue;
            var frame = new Frame { Method = d.Fn, Il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader() };
            if (Instructions(frame, annotated: false) is not { } code) continue;
            Val? Capture(int p) => code[p].Code == ILOpCode.Ldfld
                ? d.Target!.Clo!.Fields.GetValueOrDefault(FieldName(m, code[p].Operand)) : null;
            // a[k] != key
            if (code.Count == 10 && code[3].Code == ILOpCode.Ldelem_i4 && code[6].Code == ILOpCode.Ceq &&
                code[7].Code == ILOpCode.Ldc_i4_0 && code[8].Code == ILOpCode.Ceq &&
                Capture(1)?.Span is { } source && Capture(5) is { Width: 32 } key)
                yield return new(source.Mem, end, Key: key);
            // k == 0 || a[k-1] <= a[k]
            if (code.Count == 18 && code[1].Code is ILOpCode.Brfalse or ILOpCode.Brfalse_s &&
                code[7].Code == ILOpCode.Ldelem_i4 && code[11].Code == ILOpCode.Ldelem_i4 &&
                code[12].Code == ILOpCode.Cgt && Capture(3)?.Span is { } array && Capture(9)?.Span == array)
                yield return new(array.Mem, end);
            // (a[k] <= cutoff) == (k < count)
            if (code.Count == 15 && code[3].Code == ILOpCode.Ldelem_i4 && code[6].Code == ILOpCode.Cgt &&
                code[12].Code == ILOpCode.Clt && code[13].Code == ILOpCode.Ceq &&
                Capture(1)?.Span is { } input && Capture(5) is { Width: 32 } x && Capture(11) is { Width: 32 } count)
                yield return new(input.Mem, end, x, count);
        }
    }
}
