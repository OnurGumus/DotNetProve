using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

// A foreach over a collection, or F#'s for ... in ... do. The enumerator
// lives in a local that only this loop uses, and its finally does nothing
// but dispose of it. So the loop visits items 0, 1, 2 and so on, and ends.
sealed partial class Proof
{
    // Where an enumerator keeps its state.
    const int IteratorPhase = 0, IteratorPosition = 4, IteratorDisposed = 8, IteratorStale = 12, IteratorBytes = 16;

    // Body first loads the current item. The code from Start on uses it.
    // Begin and End bound the code that uses the enumerator, after its store.
    internal sealed record ItemLoop(int Enumerator, int Body, int Start, int Item, int Test, int Exit, int Begin, int End, int Cleanup);

    static bool IterationCall(string? key) => key == GetIterator || DirectItems(key) || MovesItems(key) || CurrentItem(key) || key == DisposeObject;

    static bool ItemQuantifier(Callee c) => !c.HasThis && c.Key is ItemsHold or ItemsHave;
    const string ItemsHold = ContractType + "ForAll(" + EnumerableType + "<!!0>,System.Predicate`1<!!0>)Boolean`1";
    const string ItemsHave = ContractType + "Exists(" + EnumerableType + "<!!0>,System.Predicate`1<!!0>)Boolean`1";

    List<ItemLoop> FindItemLoops(Frame f)
    {
        var found = new List<ItemLoop>();
        if (UsesZeroCore() || !f.LocalSlots.Any(s => s.Kind == 'I') ||
            Instructions(f, annotated: true, forwardSwitches: true) is not { } all) return found;
        var code = all.Where(x => x.Code != ILOpCode.Nop).ToList();
        int At(int pc) => code.FindIndex(x => x.Pc >= pc);
        // ldloca for the struct of a List<T>, ldloc for an interface.
        bool Loads(Instruction x, int local) => x.Local == local && !x.StoresLocal;
        foreach (var r in f.Regions.Where(r => r.Kind == ExceptionRegionKind.Finally))
        {
            int start = At(r.TryOffset), cleanup = At(r.HandlerOffset), end = r.HandlerOffset + r.HandlerLength;
            if (start < 1 || cleanup < 0 || !code[start - 1].StoresLocal) continue;
            int local = code[start - 1].Local;
            if (f.LocalSlots[local].Kind != 'I') continue;
            var dispose = code.Skip(cleanup).TakeWhile(x => x.Pc < end).ToArray();
            bool disposes = dispose is [var a, { Code: ILOpCode.Constrained }, { Call: DisposeObject }, { Code: ILOpCode.Endfinally }] && Loads(a, local)
                || dispose is [var b, { Code: ILOpCode.Brfalse or ILOpCode.Brfalse_s } skip, var c, { Call: DisposeObject }, { Code: ILOpCode.Endfinally } last]
                    && Loads(b, local) && Loads(c, local) && skip.Target <= last.Pc && skip.Target > dispose[3].Pc
                || CastDisposes(dispose, local, code);
            if (!disposes) continue;
            Add(local, start, r.TryOffset, r.TryOffset + r.TryLength, end, r.HandlerOffset, dispose);
        }
        // The enumerator of an ImmutableArray<T> has nothing to dispose of.
        for (int start = 1; start < code.Count; start++)
            if (code[start - 1] is { StoresLocal: true, Local: var plain } && f.LocalSlots[plain] is { Kind: 'I', Type: { } type } &&
                OpenName(type) == ImmutableArrayType + "/Enumerator")
                Add(plain, start, code[start].Pc, int.MaxValue, -1, -1, []);
        // A compiler can use one local for several loops, never more.
        bool Inside(ItemLoop l, int pc) => pc < l.End && pc >= l.Begin - 3;
        found.RemoveAll(l => code.Any(x => x.Local == l.Enumerator && !found.Any(o => o.Enumerator == l.Enumerator && Inside(o, x.Pc))));
        return found;

        void Add(int local, int start, int begin, int limit, int end, int handler, Instruction[] dispose)
        {
            if (code[start].Code is not (ILOpCode.Br or ILOpCode.Br_s)) return;
            int test = At(code[start].Target), body = start + 1;
            if (test < 0 || test + 3 >= code.Count || body + 2 >= code.Count) return;
            if (!Loads(code[test], local) || !MovesItems(code[test + 1].Call) ||
                code[test + 2].Code is not (ILOpCode.Brtrue or ILOpCode.Brtrue_s) ||
                code[test + 2].Target > code[body].Pc || code[test + 2].Target < code[start].End ||
                !Loads(code[body], local) || !CurrentItem(code[body + 1].Call) ||
                code[test + 2].End > limit) return;
            if (end < 0) end = code[test + 2].End;
            // Leave any other use of the enumerator to the general rules.
            int[] mine = [code[start - 1].Pc, code[test].Pc, code[body].Pc, .. dispose.Where(x => x.Local == local).Select(x => x.Pc)];
            if (code.Any(x => x.Local == local && x.Pc >= code[start - 1].Pc && x.Pc < end && !mine.Contains(x.Pc))) return;
            // Optimized code can leave the item on the stack.
            bool stored = code[body + 2].StoresLocal;
            found.Add(new(local, code[test + 2].Target, code[stored ? body + 2 : body + 1].End, stored ? code[body + 2].Local : -1, code[test].Pc, code[test + 2].End, begin, end, handler));
        }
    }

    // F# asks an interface enumerator whether it is disposable first. The
    // local for the answer is always stored before it is read.
    static bool CastDisposes(Instruction[] dispose, int local, List<Instruction> code) =>
        dispose is [{ LoadsLocal: true } read, { Code: ILOpCode.Isinst }, { StoresLocal: true } save, { LoadsLocal: true } check,
            { Code: ILOpCode.Brfalse or ILOpCode.Brfalse_s } skip, { LoadsLocal: true } use, { Call: DisposeObject }, .. var rest]
        && rest.Length is 1 or 2 && rest.All(x => x.Code == ILOpCode.Endfinally) && rest.Any(x => x.Pc == skip.Target)
        && read.Local == local && save.Local != local && check.Local == save.Local && use.Local == save.Local
        && code.Index().All(x => x.Item.Local != save.Local || x.Item.StoresLocal
            || code.Take(x.Index).TakeLast(3).Any(y => y.Local == save.Local && y.StoresLocal));

    // Disposing of these enumerators has no effect, so an exception or a
    // return can leave the loop directly.
    void UseItemLoops(Frame f)
    {
        f.ItemLoops = FindItemLoops(f);
        if (f.ItemLoops.Count != 0)
            f.Regions = f.Regions.RemoveAll(r => r.Kind == ExceptionRegionKind.Finally && f.ItemLoops.Any(l => l.Cleanup == r.HandlerOffset));
    }

    // A number that outlives its loop is like any other local. Nothing
    // stands for a reference between two items.
    static bool ItemEscapes(List<Instruction> code, ItemLoop loop, List<ItemLoop> all) => loop.Item >= 0 && code.Any(x =>
        x.Local == loop.Item && !x.StoresLocal && !all.Any(l => l.Item == loop.Item && x.Pc >= l.Start && x.Pc < l.Test));

    RefV IteratorField(RefV at, int offset) => new(at.Mem, Smt.Const((ulong)offset, 64));

    // How many items the loop has started on.
    Val VisitedItems(State st, ItemLoop loop)
    {
        var at = st.Locals[loop.Enumerator].Ref ?? throw new Unsupported("an unknown enumerator");
        var phase = LoadMem(st.Mem, IteratorField(at, IteratorPhase), 4);
        return _s.Ite(_s.NonZero(phase), _s.Binary("bvadd", LoadMem(st.Mem, IteratorField(at, IteratorPosition), 4), OneIndex), ZeroIndex);
    }

    IteratorSource ItemSource(State st, ItemLoop loop) => KnownIterator(st.Locals[loop.Enumerator]) is { Step.K: 1, First.K: 0 } source
        ? source : throw new Unsupported("a foreach over an unknown sequence");

    Val ItemCount(IteratorSource source) => _s.Binary("bvadd", source.Last, OneIndex);

    // Any number of finished iterations. Nothing else moves this
    // enumerator, and the next MoveNext throws if the list has changed.
    void ArbitraryItem(State st, ItemLoop loop, Cond path)
    {
        var source = ItemSource(st, loop);
        var at = st.Locals[loop.Enumerator].Ref!;
        Val visited = _s.Fresh($"visited{_regions.Count}_{_havocs++}", 32);
        st.Path = _s.And(st.Path, _s.Compare("bvule", visited, ItemCount(source)));
        string mem = ZeroMem();
        st.Mem = st.Mem.SetItem(at.Mem, mem);
        st.Mem = StoreMem(st.Mem, at.Mem, IteratorField(at, IteratorPhase).Offset, _s.FromCond(_s.NonZero(visited)), 4);
        st.Mem = StoreMem(st.Mem, at.Mem, IteratorField(at, IteratorPosition).Offset, _s.Binary("bvsub", visited, OneIndex), 4);
        if (source.Collection >= 0) st.Mem = st.Mem.SetItem(source.Collection, source.Version!);
        // The end of the body checks that the dictionary is still the same.
        if (_keyViews.TryGetValue(source.Collection, out var keys)) st.Mem = st.Mem.SetItem(keys.Table, keys.Version);
        _loopValues.Add((_obligations.Count, path, visited.Smt, new Slot(32, 32, true), $"foreach IL_{loop.Test:x4} items visited"));
    }

    Cond UnchangedItems(State st, ItemLoop loop)
    {
        int list = ItemSource(st, loop).Collection;
        if (list < 0) return Cond.True;
        RequireCurrentKeys(st, list);
        return _s.Not(_s.NonZero(LoadMem(st.Mem, IteratorField(st.Locals[loop.Enumerator].Ref!, IteratorStale), 4)));
    }

    // Called for every change to a list through its own members.
    void StaleIterators(State st, int list)
    {
        if (!_iterates) return;
        // Some collections allow a change that others refuse.
        Val moved = _standardLists.ContainsKey(list) ? _s.Fresh($"stale{_havocs++}", 32) : OneIndex;
        foreach (int r in st.Mem.Keys.Where(r => _regions[r].Iterator?.Collection == list).ToList())
            st.Mem = StoreMem(st.Mem, r, Smt.Const(IteratorStale, 64), moved, 4);
    }

    bool _iterates;

    // Forgotten memory may include the list that a foreach is reading, but
    // no call or inner loop can move the enumerator in its local.
    ImmutableDictionary<int, string> KeepIterators(ImmutableDictionary<int, string> before, ImmutableDictionary<int, string> after)
    {
        if (!_iterates || before == after) return after;
        foreach (int r in before.Keys)
        {
            if (_regions[r].Iterator is not { Private: true } source) continue;
            after = after.SetItem(r, before[r]);
            if (source.Collection >= 0 && MemoryVersion(after, source.Collection) != MemoryVersion(before, source.Collection))
                after = StoreMem(after, r, Smt.Const(IteratorStale, 64), _s.Fresh($"stale{_havocs++}", 32), 4);
        }
        return after;
    }

    // Unroll a short list instead. It needs no invariant.
    const int ShortItems = 8;
    bool InductItems(State st, ItemLoop loop)
    {
        var count = ItemCount(ItemSource(st, loop));
        return count.K is ulong n ? n > ShortItems
            : Feasible(_s.And(st.Path, _s.Compare("bvult", Smt.Const(ShortItems, 32), count)));
    }

    bool KnownItems(Val v, string item) => v.List?.Raw is { } raw ? raw.Item == item : v.Strings is { Length: null } ? item == "String" : WholeArray(v) is int array ? _regions[array].ArrayOf == ArrayElem(item)
        : v is { Smt: "read-only list", Items: { } owner } ? KnownItems(owner.Peek(), item)
        : v.Ref is { Offset.K: 0 } at && _regions[at.Mem].Fields?.Type == ListPrefix + item + ">";

    // The items of a list, an array or a collection input as they are now.
    // List<T>'s own GetEnumerator can't be overridden. Through an interface
    // a class derived from List<T> can supply another.
    IteratorSource? ItemsOf(State st, Val source, string item, Frame f, int pc, bool direct = false)
    {
        if (source is { Smt: "read-only list", Items: { } owner }) source = owner.Peek();
        CheckElementName(item);
        if (source.List is { Raw: { } raw } list)
            return raw.Item != item ? null : new(item, ZeroIndex, _s.Binary("bvsub", list.Length, OneIndex), OneIndex, list) { Current = (_, i) => list.At(i) };
        if (WholeArray(source) is int array && _regions[array].ArrayOf == ArrayElem(item) && !LogicalArray(item))
        {
            var slot = SlotOf(item);
            var span = source.Span!;
            return slot.Kind != 's' || IsStruct(slot) && !PlainStruct(item) ? null
                : new(item, ZeroIndex, _s.Binary("bvsub", ReadArrayLength(st, source, f, pc), OneIndex), OneIndex)
                    { Current = (now, i) => Load(now, new(span.Mem, _s.Binary("bvadd", span.Start, ScaledBytes(i, span.ElemBytes))), slot, f, pc), Array = span.Mem };
        }
        if (WholeArray(source) is int objects && SharedOf(item) is { } c && _regions[objects].ArrayOf == ArrayElem(item))
        {
            var span = source.Span!;
            return new(item, ZeroIndex, _s.Binary("bvsub", ReadArrayLength(st, source, f, pc), OneIndex), OneIndex)
                { Current = (now, i) => ReadSharedElement(c, now.Mem, new(span.Mem, _s.Binary("bvadd", span.Start, ScaledBytes(i, AddressBytes)))), Array = span.Mem };
        }
        if (source.Strings is { Length: null } texts && Primitive(item) == "String")
        {
            if (!direct && !_regions[texts.Region].Exact && !_standardLists.ContainsKey(texts.Region)) AssumeStandardCollection(f.Method);
            UseArray(st, texts.Region, f.Method, pc);
            SpanV rows = ListElements(st, texts.Region, StringIdBytes, "get_Item", ListStorageBytes(SlotOf(item)));
            var kept = st.Mem;
            return new(item, ZeroIndex, _s.Binary("bvsub", rows.Length, OneIndex), OneIndex)
            {
                Collection = texts.Region, Version = MemoryVersion(st.Mem, texts.Region),
                Current = (now, i) =>
                {
                    RequireCurrentKeys(now, texts.Region);
                    UseKey(now, texts.Region, i);
                    SharedListRead(i);
                    return StringOf(LoadItem(kept, new(texts.Region, _s.Binary("bvadd", rows.Start, ScaledBytes(i, StringIdBytes))), i, StringIdBytes));
                }
            };
        }
        if (source.Ref is not { Offset.K: 0 } at || _regions[at.Mem].Fields?.Type != ListPrefix + item + ">") return null;
        if (BuilderElement(item) == null) NeedSharedList(item);
        if (ListElem(ListPrefix + item + ">") == null) return null;
        if (!direct && !ExactCollection(st, at.Mem)) AssumeStandardCollection(f.Method);
        UseArray(st, at.Mem, f.Method, pc);
        var shared = SharedOf(item);
        Slot element = SlotOf(item);
        int bytes = shared != null ? AddressBytes : ListElementBytes(element);
        SpanV items = ListElements(st, at.Mem, bytes, "get_Item", ListStorageBytes(element));
        var memory = st.Mem;
        if (shared != null || element.Number == NumberKind.Bits)
            UseDistinctItems(st, f, at.Mem, items.Length, i =>
            {
                var offset = new RefV(at.Mem, _s.Binary("bvadd", items.Start, ScaledBytes(i, bytes)));
                var raw = LoadItem(memory, offset, i, bytes);
                return shared != null ? SharedElement(shared, raw).Ref!.Offset : ReadScalar(raw, element);
            });
        return new(item, ZeroIndex, _s.Binary("bvsub", items.Length, OneIndex), OneIndex)
        {
            Collection = at.Mem, Version = MemoryVersion(st.Mem, at.Mem),
            Current = (now, i) =>
            {
                var offset = new RefV(at.Mem, _s.Binary("bvadd", items.Start, ScaledBytes(i, bytes)));
                SharedListRead(i);
                RequireCurrentKeys(now, at.Mem);
                UseKey(now, at.Mem, i);
                var raw = LoadItem(memory, offset, i, bytes);
                return shared == null ? ReadScalar(raw, element) : SharedElement(shared, raw);
            }
        };
    }

    // Contract.ForAll(items, x => p(x)) and Exists.
    Cond ItemsForAll(State st, Frame f, int pc, string item, Val source, Val del, bool exists)
    {
        if (del.Del is not { } d) throw new Unsupported("Contract.ForAll of a delegate not made here");
        NumericGuard(st, _s.Not(Smt.NullOf(source)), "calls Contract.ForAll on null", f, pc, "System.ArgumentNullException");
        if (st.Path.K == false) return Cond.True;
        RequireReadOnlyPredicate(d.Fn, "a Contract.ForAll whose lambda writes memory", rangePredicate: true);
        var items = ItemsOf(st, source, item, f, pc) ?? throw new Unsupported("Contract.ForAll on an unknown collection of " + TypeShort(item));
        return Quantify(ZeroIndex, ItemCount(items), st, f, exists, false,
            (i, range) => Predicate(d, items.Current!(st, i), range, st, f));
    }
}
