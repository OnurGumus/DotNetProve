using System.Reflection.Metadata;

// The value is a reference or scalar captured at enumeration time.
// Present records the predicate's result then, even if its inputs change.
readonly record struct ListEntry(Val Item, Cond Present);

sealed partial class Proof
{
    const int MaxListEntries = 64;
    const string ListMapSignature = ListModule + "::Map(" + FunctionType + "<!!0,!!1>," + ListType + "<!!0>)" + ListType + "<!!1>`2";
    const string ListFilterCall = ListModule + "::Filter(" + FunctionType + "<!!0,Boolean>," + ListType + "<!!0>)" + ListType + "<!!0>`1";

    // The only unbounded maps summarized here are total, effect-free
    // projections. A call, allocation, branch or extra store disqualifies
    // the callback even if it eventually returns the same reference.
    Val? ForwardedList(Val fn, string[] types, ListV list)
    {
        if (fn.Clo?.Bound != null) return null;
        var call = FunctionTarget(fn, types);
        if (!DirectHelper(call) || call.Def is not { } method) return null;
        var m = method.M;
        var md = m.R.GetMethodDefinition(method.H);
        var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
        if (body.ExceptionRegions.Length != 0) return null;
        var code = Instructions(new Frame { Method = method, Il = body.GetILReader() }, annotated: false);
        if (types[0] == types[1] && code is [{ Code: ILOpCode.Ldarg_1 }, { Code: ILOpCode.Ret }])
            return ListValue(new(list.Length, list.At) { Records = list.Records });
        if (code is [{ Code: ILOpCode.Ldarg_0 }, { Code: ILOpCode.Ldfld } load, { Code: ILOpCode.Ret }]
            && fn.Clo is { } closure && ClosureModelled(closure.Type)
            && FieldTypeOf(m, load.Operand) == types[1] && CasePayload(types[1]).Kind == 'o'
            && closure.Fields.TryGetValue(FieldName(m, load.Operand), out var captured))
            return ListValue(new(list.Length, _ => captured));
        return null;
    }

    // For a concrete spine, run the actual F# closure eagerly, in list
    // order. Symbolic record lists can also use a read-only field test.
    bool TransformList(Callee call, string[] types, State st, Frame f, int pc, Func<Callee, Val[], Val?> invoke)
    {
        bool filter = call.Key == ListFilterCall;
        if (types.Length != (filter ? 1 : 2) || _indices.Count != 0 ||
            st.Stack[^1].List is not { Keep: null } list) return false;
        // Nested rows and decimal unions use the value model, including
        // ordered filtering and the aggregate attached to a mapped list.
        if (types.Any(t => RecordState(t) && UsesListRows(t) || FSharpUnion(t) == t))
            return false;
        var entries = list.Entries;
        Val? forwarded = null;
        if (entries == null && list.Length.K is not (<= MaxListEntries))
        {
            forwarded = filter ? FilterRecords(st.Stack[^2], types[0], list, st)
                : ForwardedList(st.Stack[^2], types, list);
            if (forwarded == null) return false;
        }

        Val source = PopNumber(st), fn = PopNumber(st);
        NumericGuard(st, _s.Not(Smt.NullOf(source)), "enumerates a null collection", f, pc);
        if (st.Path.K == false) return true;
        Allocates(st, "calls " + Short(call.Key), f, pc, _s.Not(_s.NonZero(list.Length)));
        if (forwarded != null)
        {
            st.Stack.Add(forwarded);
            return true;
        }
        string output = filter ? "Boolean" : types[1];
        // Avoid callbacks returning arrays or spans, which may require
        // separate continuation states at the caller's next instruction.
        CasePayload(types[0]);
        CasePayload(output);
        Slot inputSlot = SlotOf(types[0]), outputSlot = SlotOf(output);
        string element = filter ? types[0] : output;
        var result = new List<ListEntry>();
        int count = entries?.Count ?? (int)list.Length.K!.Value;
        Callee? target = null;
        for (int i = 0; i < count; i++)
        {
            ListEntry entry = entries == null ? new(list.At(Smt.Const((ulong)i, 32)), Cond.True) : entries[i];
            if (entry.Present.K == false) continue;
            var before = st.Mem;
            Cond skipped = _s.And(st.Path, _s.Not(entry.Present));
            st.Path = _s.And(st.Path, entry.Present);
            if (st.Path.K != false)
            {
                target ??= FunctionTarget(fn, [types[0], output]);
                var value = invoke(target, DelegateArgs(new(fn, target.RequireDefinition()), StoreTo(entry.Item, inputSlot)));
                if (value == null) st.Path = Cond.False;
                else
                {
                    var returned = StoreTo(value, outputSlot);
                    result.Add(filter
                        ? new(entry.Item, _s.And(entry.Present, _s.NonZero(returned)))
                        : new(returned, entry.Present));
                }
            }
            // A previous filter may have omitted this slot. Its callback
            // must have no effects or obligations on the omitted path.
            if (skipped.K != false)
            {
                st.Mem = MergeMem(entry.Present, st.Mem, before);
                st.Path = _s.Or(skipped, st.Path);
            }
            if (st.Path.K == false) return true;
        }
        st.Stack.Add(SelectedList(result, element));
        return true;
    }

    Val SelectedList(List<ListEntry> entries, string element)
    {
        // Rank is the number of retained predecessors. No predicate or
        // mapping function is re-evaluated when the list is indexed.
        Val length = ZeroIndex;
        var rank = new Val[entries.Count];
        for (int i = 0; i < entries.Count; i++)
        {
            rank[i] = length;
            length = _s.Binary("bvadd", length, _s.FromCond(entries[i].Present));
        }
        Val At(Val index)
        {
            if (entries.Count == 0) return CaseZero(element);
            var item = entries[0].Item;
            for (int i = 1; i < entries.Count; i++)
                item = _s.Ite(_s.And(entries[i].Present, _s.Compare("=", index, rank[i])), entries[i].Item, item);
            return item;
        }
        return ListValue(new(length, At) { Entries = entries });
    }
}
