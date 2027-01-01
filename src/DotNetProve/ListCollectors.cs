sealed partial class Proof
{
    const string CollectorType = "Microsoft.FSharp.Core.CompilerServices.ListCollector`1";
    const string CollectorAdd = CollectorType + "::Add(!0)Void";
    const string ManyArgs = "(System.Collections.Generic.IEnumerable`1<!0>)";
    const string CollectorMany = CollectorType + "::AddMany" + ManyArgs + "Void";
    const string CollectorFinish = CollectorType + "::AddManyAndClose" + ManyArgs + ListType + "<!0>";
    const string CollectorClose = CollectorType + "::Close()" + ListType + "<!0>";

    // The reversed prefix is private to a local collector. Prepend keeps
    // conditional yields sharing their old tail at control-flow joins.
    Val EmptyCollector(string item)
    {
        // A conditional first yield can read the empty branch at a join.
        // Match the IL stack width of a yield, including native integers.
        string type = Primitive(item);
        Val zero = PrimitiveRules.Integral(type) ? ZeroScalar(ScalarSlot(type)) : ZeroIndex;
        return ListValue(new(ZeroIndex, _ => zero));
    }

    ListV PrependBlock(Val length, Val count, Func<Val, Val> read, ListV tail)
    {
        Val At(Val i)
        {
            var inside = _s.Compare("bvult", i, count);
            if (inside.K == true) return read(i);
            var earlier = tail.At(_s.Binary("bvsub", i, count));
            return inside.K == false ? earlier : SelectListItem(inside, read(i), earlier);
        }
        return new(length, At) { Block = (count, read, tail) };
    }

    bool CollectorCall(Callee call, string[] types, State st, Frame f, int pc)
    {
        if (call.Key is not (CollectorAdd or CollectorClose or CollectorMany or CollectorFinish) || !call.HasThis ||
            !FSharpMember(call) || types is not [var type]) return false;
        var receiver = st.Stack[^(call.Key == CollectorClose ? 1 : 2)];
        if (receiver.Held is not { IsArg: false, Index: var local } ||
            f.LocalSlots[local] is not { Kind: 'Y', Type: var owner } ||
            owner != CollectorType + "<" + type + ">")
            throw new Unsupported("a non-local F# list collector");
        CheckElementName(type);
        bool record = ReferenceListElement(type);
        bool text = Primitive(type) == "String";
        if (!record && !text && !PrimitiveRules.Integral(Primitive(type)))
            throw new Unsupported("an F# list collector of " + type);
        Val Pack(Val item) => record ? ObjectId(item) ?? throw new Unsupported("an unresolved yielded record")
            : StoreTo(item, SlotOf(type));
        var prefix = Indexed(st.Locals[local].List);
        if (call.Key is CollectorMany or CollectorFinish)
        {
            var source = PopNumber(st);
            if (source.List == null) throw new Unsupported("yield! of a non-list sequence");
            if (f.NoAlloc) throw new Unsupported("allocation in an F# list yield!");
            NumericGuard(st, _s.Not(Smt.NullOf(source)), "reads a null list", f, pc);
            var items = Indexed(source.List);
            var length = _s.Binary("bvadd", prefix.Length, items.Length);
            NumericGuard(st, _s.Compare("bvsge", length, ZeroIndex), "list exceeds Int32 length", f, pc);
            // The collector stores the reverse of the output. The last
            // element of the appended list comes before the old prefix.
            if (text && source.Items is { } strings)
            {
                // Store computed strings on the yielding path, before an
                // indexed read can merge spans from different allocations.
                var block = Indexed(EmptyCollector(type).List);
                foreach (var item in strings)
                    block = Prepend(_s.Binary("bvadd", block.Length, OneIndex),
                        SequenceStringId(item, st, f), block, Cond.True);
                prefix = PrependBlock(length, items.Length, block.At, prefix);
            }
            else
            {
                var last = _s.Binary("bvsub", items.Length, OneIndex);
                // Indexed reads can happen after Close, on a different
                // branch. Capture the store path and memory at yield time.
                var path = st.Path;
                var memory = st.Mem;
                Val Read(Val i)
                {
                    var item = items.At(_s.Binary("bvsub", last, i));
                    if (!text) return Pack(item);
                    var selected = _s.And(path, _s.Compare("bvult", i, items.Length));
                    if (item.Span is not { Id: null }) return StringIdToStore(item, selected);
                    var store = new State { Path = selected, Mem = memory, Stack = [] };
                    var id = SequenceStringId(item, store, f);
                    // A deferred store cannot extend the original state's
                    // path. Guard its content predicate by block membership.
                    if (store.Path != selected)
                        _s.Defs.Append($"(assert (=> {selected.Smt} {store.Path.Smt}))\n");
                    return id;
                }
                prefix = PrependBlock(length, items.Length, Read, prefix);
            }
            if (call.Key == CollectorMany)
            {
                PopNumber(st);
                st.Locals[local] = ListValue(prefix);
                return true;
            }
        }
        if (call.Key == CollectorAdd)
        {
            var item = PopNumber(st);
            PopNumber(st);
            if (Allocates(st, "yields an F# list element", f, pc))
            {
                st.Path = Cond.False;
                return true;
            }
            var value = text ? SequenceStringId(item, st, f) : Pack(item);
            var length = _s.Binary("bvadd", prefix.Length, OneIndex);
            NumericGuard(st, _s.Compare("bvsge", length, ZeroIndex), "list exceeds Int32 length", f, pc);
            st.Locals[local] = ListValue(Prepend(length, value, prefix, Cond.True));
        }
        else
        {
            PopNumber(st);
            st.Locals[local] = EmptyCollector(type);
            var last = _s.Binary("bvsub", prefix.Length, OneIndex);
            Val At(Val i)
            {
                var value = prefix.At(_s.Binary("bvsub", last, i));
                if (text) return StringOf(value);
                return record ? RecordAt(value, type, "yield " + value.Smt, Cond.False, required: false) : value;
            }
            st.Stack.Add(ListValue(new(prefix.Length, At)));
        }
        return true;
    }
}
