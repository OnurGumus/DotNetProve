using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    // Match fsc's optimized tail recursion. The empty result is the
    // identity. A nonempty iteration either returns its opposite or
    // repeats on the actual tail with every capture unchanged.
    bool RecordScanLoop(Callee c, string? type, out bool exists)
    {
        exists = false;
        if (type == null || c.HasThis || c.Def is not { M.IsFSharp: true } fn ||
            c.Sig.ReturnType != "Boolean" || !MethodName(c.Key).StartsWith("loop@", StringComparison.Ordinal)
            || c.Sig.ParameterTypes is not [.., var last] || last != ListType + "<" + type + ">") return false;
        int n = c.Sig.ParameterTypes.Length - 1;
        if (n > 8 || c.Sig.ParameterTypes.Take(n).Any(t => t is not ("Int32" or "Int64" or "Boolean"))) return false;
        var m = fn.M;
        var md = m.R.GetMethodDefinition(fn.H);
        if (md.RelativeVirtualAddress == 0) return false;
        var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
        if (body.ExceptionRegions.Length != 0 ||
            Instructions(new Frame { Method = fn, Il = body.GetILReader() }, false) is not { Count: > 0 } code) return false;
        int i = code[0].Code == ILOpCode.Nop ? 1 : 0;
        if (code.Count < i + 16) return false;
        bool Read(int at, string name)
        {
            if (code[at].Code != ILOpCode.Call) return false;
            var call = world.Resolve(m, MetadataTokens.EntityHandle(code[at].Operand));
            return FSharpMember(call) && call.HasThis && Short(call.Key) == ListType + "::" + name;
        }
        if (code[i].Argument != n || !Read(i + 1, "get_TailOrNull")
            || code[i + 2].Code is not ILOpCode.Brfalse_s || code[i + 2].Target != code[i + 4].Pc
            || code[i + 3].Code is not ILOpCode.Br_s || code[i + 3].Target != code[i + 6].Pc
            || IntLiteral(code[i + 4]) is not (0 or 1) || code[i + 5].Code != ILOpCode.Ret
            || code[i + 6].Argument != n || code[i + 7].Code != ILOpCode.Stloc_0
            || code[i + 8].Code != ILOpCode.Ldloc_0 || !Read(i + 9, "get_TailOrNull")
            || code[i + 10].Code != ILOpCode.Stloc_1 || code[i + 11].Code != ILOpCode.Ldloc_0
            || !Read(i + 12, "get_HeadOrDefault") || code[i + 13].Code != ILOpCode.Stloc_2) return false;
        exists = IntLiteral(code[i + 4]) == 0;
        i += 14;
        bool Step(int k)
        {
            if (k + 2 * n + 2 >= code.Count) return false;
            for (int arg = 0; arg < n; arg++)
                if (code[k++].Argument != arg) return false;
            if (code[k++].Code != ILOpCode.Ldloc_1) return false;
            for (int arg = n; arg >= 0; arg--)
                if (code[k].Code != ILOpCode.Starg_s || code[k++].Operand != arg) return false;
            return code[k].Code is ILOpCode.Br or ILOpCode.Br_s && code[k].Target == 0;
        }
        var starts = new HashSet<int>();
        var jumps = new List<int>();
        bool step = false;
        var stores = new Dictionary<int, int>();
        for (; i < code.Count; i++)
        {
            var op = code[i];
            starts.Add(op.Pc);
            if (Step(i))
            {
                step = true;
                i += 2 * n + 2;
                continue;
            }
            if (IntLiteral(op) == (exists ? 1 : 0) && i + 1 < code.Count && code[i + 1].Code == ILOpCode.Ret)
            {
                i++;
                continue;
            }
            if (op.Code.IsBranch())
            {
                if (op.Target <= op.Pc) return false;
                jumps.Add(op.Target);
            }
            else if (op.StoresLocal && op.Local > 2)
            {
                if (!stores.TryAdd(op.Local, op.Pc)) return false;
            }
            else if (op.LoadsLocal && op.Local > 2)
            {
                // A temporary cannot carry a value across iterations.
                if (!stores.TryGetValue(op.Local, out int from) ||
                    code.Any(j => j.Pc < from && j.Target > from && j.Target <= op.Pc)) return false;
            }
            else if (op.Argument >= 0 && op.Argument < n || op.Code == ILOpCode.Ldloc_2) continue;
            else if (op.Code == ILOpCode.Call)
            {
                if (!ScanHelper(m, op)) return false;
            }
            else if (!ScanInstruction(code, i)) return false;
        }
        return step && jumps.All(starts.Contains);
    }

    // Only local stores and separately validated calls are allowed. The IL can divide
    // a 64-bit constant by a literal (e.g. a sentinel divided by two).
    static bool ScanInstruction(List<Instruction> code, int i)
    {
        var op = code[i];
        if (op.Code == ILOpCode.Div)
            return i >= 2 && code[i - 1].Code == ILOpCode.Conv_i8 && IntLiteral(code[i - 2]) is > 0
                && !code.Any(b => b.Target == op.Pc || b.Target == code[i - 1].Pc);
        return op.Code is ILOpCode.Nop or ILOpCode.Ldfld or ILOpCode.Ldflda
            or ILOpCode.Ldnull or >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i8
            or >= ILOpCode.Ceq and <= ILOpCode.Clt_un or ILOpCode.Conv_i8 or ILOpCode.Add or ILOpCode.Sub
            or ILOpCode.And or ILOpCode.Or;
    }

    // The same head can be observed after a later scan. Re-evaluate only
    // side-effect-free field expressions in the original memory snapshot.
    bool ReadOnlyHead(MethodRef fn, bool helper = false)
    {
        var m = fn.M;
        var md = m.R.GetMethodDefinition(fn.H);
        if (!m.IsFSharp || md.RelativeVirtualAddress == 0 || md.GetGenericParameters().Count != 0) return false;
        var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
        if (body.ExceptionRegions.Length != 0 ||
            Instructions(new Frame { Method = fn, Il = body.GetILReader() }, false) is not { } code) return false;
        for (int i = 0; i < code.Count; i++)
        {
            var op = code[i];
            if (op.Argument >= 0 || op.LoadsLocal || op.StoresLocal || op.Code == ILOpCode.Ret ||
                op.Code.IsBranch() && op.Target > op.Pc || ScanInstruction(code, i)) continue;
            if (helper || op.Code != ILOpCode.Call || !ScanHelper(m, op)) return false;
        }
        return true;
    }

    bool ScanHelper(Module m, Instruction op)
    {
        var call = world.Resolve(m, MetadataTokens.EntityHandle(op.Operand));
        return !call.HasThis && call.Sig.ReturnType == "Boolean" && call.Def is { } target
            && target.M == m && DirectHelper(call) && ReadOnlyHead(target, helper: true);
    }

    Func<Val, Cond> RecordBody(Callee c, bool loop, DelegateV? d, Val[] args, ListV list, State st, Frame f, int pc)
    {
        if (_machine != null || !list.DirectRecords || !loop && !ReadOnlyHead(d!.Fn))
            throw new Unsupported("an unsupported F# record list predicate");
        // For a verified tail step, running the singleton computes exactly
        // the head test. A miss goes to the empty case. ScanRecords applies
        // this test to witnesses at arbitrary indices of the original list.
        var path = _s.And(st.Path, _s.NonZero(list.Length));
        var memory = st.Mem;
        var checks = f.ChecksAt(pc);
        var cache = new Dictionary<string, Cond>();
        return item =>
        {
            var id = ObjectId(item) ?? throw new Unsupported("a list record without an ID");
            if (cache.TryGetValue(id.Smt, out var result)) return result;
            var actual = loop ? (Val[])args.Clone() : DelegateArgs(d!, item);
            if (loop) actual[^1] = ListValue(new(OneIndex, _ => item));
            var target = loop ? c.RequireDefinition() : d!.Fn;
            if (_s.RecordHead) throw new Unsupported("a nested record scan");
            _s.RecordHead = true;
            try
            {
                var returns = Run(target, actual, [], path, memory, checks: checks);
                return cache[id.Smt] = PredicateResult(returns);
            }
            finally { _s.RecordHead = false; }
        };
    }
}
