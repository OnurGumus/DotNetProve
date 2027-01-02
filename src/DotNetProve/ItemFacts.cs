using System.Reflection.Metadata;

// A foreach has no index, so its invariant can't say which items it has
// finished. Guess that from the method's contract. Items still to come
// meet its Requires and the finished ones meet its Ensures. A guess is
// checked like a written invariant, and dropped if that check fails.
sealed partial class Proof
{
    const string IndexesHold = ContractType + "ForAll(Int32,Int32,System.Predicate`1<Int32>)Boolean";
    internal const string WrongItemFact = "a guess about a foreach";

    sealed record ItemFact(int Pc, bool Visited, bool Indexed, DelegateV Predicate);

    readonly HashSet<(MethodRef Method, int Loop, int Pc)> _wrongFacts = [];
    readonly Dictionary<int, (MethodRef Method, int Loop, int Pc)> _itemChecks = [];

    List<ItemFact> ItemFacts(Frame f, ItemLoop loop, State st)
    {
        var facts = new List<ItemFact>();
        // Without shared objects nothing a loop writes can change an item.
        if (_shared.Count == 0 || !WritesMemory(f.Method) || Contracts(f.Method) is not { BlockEnd: > 0 } block ||
            Instructions(f, annotated: true, forwardSwitches: true) is not { } all) return facts;
        var source = ItemSource(st, loop);
        var code = all.Where(x => x.Pc < block.BlockEnd && x.Code != ILOpCode.Nop).ToList();
        for (int i = 0; i < code.Count; i++)
        {
            bool indexed = code[i].Call == IndexesHold;
            if (!indexed && code[i].Call != ItemsHold || _wrongFacts.Contains((f.Method, loop.Test, code[i].Pc))) continue;
            if (code.Skip(i).FirstOrDefault(x => x.Call?.StartsWith(ContractType, StringComparison.Ordinal) == true &&
                    Short(x.Call)[ContractType.Length..] is "Requires" or "Ensures")?.Call is not string clause) continue;
            if (CallbackArgument(f, code, i, st, out int first) is not { } predicate || NestsQuantifier(predicate.Fn)) continue;
            int load = first - 1;
            // An ImmutableArray<T> is a struct. F# also casts the box.
            if (load >= 2 && code[load].Code == ILOpCode.Unbox_any && code[load - 1].Code == ILOpCode.Box) load--;
            if (load >= 1 && code[load].Code == ILOpCode.Box) load--;
            if (indexed)
            {
                // ForAll(0, items.Count, i => p(items[i]))
                if (load >= 0 && code[load].Code == ILOpCode.Conv_i4) load--;
                if (load < 1 || code[load].Code != ILOpCode.Ldlen &&
                    code[load].Call?.EndsWith("::get_Count()Int32", StringComparison.Ordinal) != true) continue;
                load--;
            }
            // The keys of the same dictionary.
            if (load >= 1 && KeysCall(code[load].Call)) load--;
            if (load >= 1 && code[load].Code == ILOpCode.Ldfld) load--;
            if (load < 0 || indexed && (load < 1 || IntLiteral(code[load - 1]) != 0) ||
                LoadedValue(f, code, load, st) is not { } from || !SameItems(from, source)) continue;
            facts.Add(new(code[i].Pc, Short(clause)[ContractType.Length..] == "Ensures", indexed, predicate));
        }
        return facts;
    }

    // A parameter, a local or one that a lambda captures.
    static Val? LoadedValue(Frame f, List<Instruction> code, int at, State st)
    {
        var x = code[at];
        int index = x.LoadsLocal ? x.Local : x.Argument;
        var values = x.LoadsLocal ? st.Locals : st.Args;
        if ((uint)index >= values.Length || x.Code is ILOpCode.Ldarga or ILOpCode.Ldarga_s or ILOpCode.Starg or ILOpCode.Starg_s) return null;
        return code[at + 1].Code == ILOpCode.Ldfld
            ? values[index].Clo?.Fields.GetValueOrDefault(FieldName(f.Method.M, code[at + 1].Operand)) : values[index];
    }

    bool SameItems(Val v, IteratorSource source) => source.Items != null && ReferenceEquals(v.List, source.Items) ||
        source.Collection >= 0 && v.Ref is { Offset.K: 0 } at && at.Mem == source.Collection ||
        source.Array >= 0 && WholeArray(v) == source.Array ||
        v.Table is { } table && _keyViews.TryGetValue(source.Collection, out var keys) && keys.Table == table.Region;

    // The lambda passed to this call and where its expression starts.
    DelegateV? CallbackArgument(Frame f, List<Instruction> code, int call, State st, out int first)
    {
        first = call - 9;
        if (first >= 0 && code[first].Code == ILOpCode.Ldsfld)
        {
            var reader = f.Il;
            reader.Offset = code[first].End;
            return CachedDelegate(f.Method, code[first].Pc, code[first].Operand, ref reader, out var cached) ? cached.Del : null;
        }
        first = call - 3;
        if (first < 0 || code[call - 1].Code != ILOpCode.Newobj || !IsDelegateCtor(code[call - 1].Call) ||
            code[call - 2].Code != ILOpCode.Ldftn || Called(f.Method, code[call - 2]).Def is not { } fn) return null;
        if (code[first].LoadsLocal) return st.Locals[code[first].Local].Clo != null ? new(st.Locals[code[first].Local], fn) : null;
        if (code[first].Code == ILOpCode.Ldnull) return new(null, fn);
        // F# passes the captured values to the lambda's constructor.
        if (code[first].Code != ILOpCode.Newobj || Called(f.Method, code[first]) is not { Def: { } made } ctor || !ClosureModelled(DeclaringType(made))) return null;
        int captured = ctor.Sig.ParameterTypes.Length;
        first -= captured;
        if (first < 0) return null;
        var closure = new Closure(DeclaringType(made), _indices.Count);
        var body = Instructions(new Frame { Method = made, Il = Body(made).GetILReader() }, annotated: true)!.Where(x => x.Code != ILOpCode.Nop).ToList();
        for (int i = 1; i < body.Count; i++)
        {
            if (body[i].Code != ILOpCode.Stfld) continue;
            int from = body[i - 1].Argument - 1;
            if ((uint)from >= captured || LoadedValue(f, code, first + from, st) is not { } value) return null;
            closure.Fields[FieldName(made.M, body[i].Operand)] = value;
        }
        return new(new Val("closure", 0, null, Clo: closure), fn);
    }

    Callee Called(MethodRef method, Instruction x) => world.Resolve(method.M, System.Reflection.Metadata.Ecma335.MetadataTokens.EntityHandle(x.Operand));

    static MethodBodyBlock Body(MethodRef method) =>
        method.M.Pe.GetMethodBody(method.M.R.GetMethodDefinition(method.H).RelativeVirtualAddress);

    bool NestsQuantifier(MethodRef lambda)
    {
        var md = lambda.M.R.GetMethodDefinition(lambda.H);
        return md.RelativeVirtualAddress == 0 || Instructions(new Frame { Method = lambda, Il = Body(lambda).GetILReader() },
            annotated: true, forwardSwitches: true)?.Any(x => x.Call?.StartsWith(ContractType, StringComparison.Ordinal) == true) != false;
    }

    // The guess at this point of the loop, or null when it can't be read.
    Cond? StateItemFact(Frame f, ItemLoop loop, ItemFact fact, State st)
    {
        var source = ItemSource(st, loop);
        Val visited = VisitedItems(st, loop), count = ItemCount(source);
        int depth = _indices.Count;
        _quiet++;
        try
        {
            return Quantify(fact.Visited ? ZeroIndex : visited, fact.Visited ? visited : count, st, f, false, false, (i, range) =>
                Predicate(fact.Predicate, fact.Indexed ? i : source.Current!(st, i), range, st, f));
        }
        catch (Unsupported)
        {
            while (_indices.Count > depth) _indices.Pop();
            _wrongFacts.Add((f.Method, loop.Test, fact.Pc));
            return null;
        }
        finally { _quiet--; }
    }

    void ApplyItemFacts(Frame f, ItemLoop loop, List<ItemFact> facts, State head, bool assume)
    {
        foreach (var fact in facts)
        {
            if (_wrongFacts.Contains((f.Method, loop.Test, fact.Pc)) || StateItemFact(f, loop, fact, head) is not { } holds) continue;
            int check = _obligations.Count;
            if (!assume) Oblige(head, holds, WrongItemFact, f.Method, loop.Test);
            if (_obligations.Count > check) _itemChecks[check] = (f.Method, loop.Test, fact.Pc);
            head.Path = _s.And(head.Path, holds);
        }
    }

    void RejectItemFacts(Dictionary<int, (string Answer, string Model)> answers)
    {
        int known = _wrongFacts.Count;
        foreach (var (check, fact) in _itemChecks)
            if (answers.TryGetValue(check, out var answer) && answer.Answer != "unsat") _wrongFacts.Add(fact);
        if (_wrongFacts.Count > known) throw new Unsupported(WrongItemFact);
    }

    public Proof? DropItemFacts(Unsupported e) => e.Message == WrongItemFact ? Restart(PruneCalls, _testedWriters) : null;
}
