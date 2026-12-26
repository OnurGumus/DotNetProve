using System.Reflection;

sealed partial class Proof
{
    // Keep separate receiver paths for nested field reads only for
    // types actually read back from a builder in this proof.
    readonly HashSet<string> _builderReads = new();

    bool ReferenceRecord(string type) =>
        RecordState(type) && world.Types[type] is { } def &&
        !IsValueType(def.M, def.M.R.GetTypeDefinition(def.H));

    // An F# record stored in a fresh ResizeArray keeps its object identity.
    // Restrict the shape to getter-only records with inline data. A
    // field address can still be taken, so load through the object ID
    // on each access instead of treating a record as a value copy.
    bool RecordBuilderElement(string element)
    {
        if (!ReferenceRecord(element) || !ReferenceListElement(element) || InvariantOf(element) != null)
            return false;
        var (m, h) = world.Types[element]!.Value;
        var td = m.R.GetTypeDefinition(h);
        var properties = ReadOnlyProperties(m, td);
        foreach (var fh in td.GetFields())
        {
            var field = m.R.GetFieldDefinition(fh);
            if ((field.Attributes & FieldAttributes.Static) != 0) continue;
            string name = m.R.GetString(field.Name);
            if (!name.EndsWith('@') || !properties.Contains(name[..^1]) ||
                SettableOutside(m, field))
                return false;
        }
        return LayoutOf(element).Fields.All(f => f.Slot.Kind == 's' &&
            (!IsStruct(f.Slot) || PlainStruct(f.Slot.RequireType())));
    }

    bool FreshRecordBuilder(int k, string type) =>
        _regions[k] is { PreExisting: false, Exact: true, Fields: { } layout } &&
        layout.Type == ListPrefix + type + ">";

    Val BuilderRecord(Val id, string type)
    {
        _builderReads.Add(type);
        return RecordAt(id, type, "builder " + id.Smt, Cond.False, required: false);
    }

    bool RecordBuilderSnapshot(Callee call, string[] types, State st, Frame f, int pc)
    {
        if (call.Key != SeqModule + "ToList(" + LinqSource + ")" + ListType + "<!!0>`1" ||
            call.HasThis || !FSharpMember(call) || types is not [var type] ||
            !RecordBuilderElement(type) || st.Stack[^1].Ref is not { Offset.K: 0 } at ||
            !FreshRecordBuilder(at.Mem, type)) return false;
        var builder = PopNumber(st);
        if (Smt.NullOf(builder).K != false)
            throw new Unsupported("List.ofSeq on a possibly null record builder");
        if (f.NoAlloc) throw new Unsupported("allocation in List.ofSeq");
        UseArray(st, at.Mem, f.Method, pc);
        var slot = SlotOf(type);
        var items = ListElements(st, at.Mem, ListElementBytes(slot), "ToList", ListStorageBytes(slot));
        // List.ofSeq snapshots the spine, including duplicate references.
        // Read from that memory version after any later edits or Clear.
        var memory = st.Mem;
        Val At(Val i)
        {
            var offset = _s.Binary("bvadd", items.Start, ScaledBytes(i, items.ElemBytes));
            return BuilderRecord(LoadMem(memory, new(at.Mem, offset), items.ElemBytes), type);
        }
        st.Stack.Add(ListValue(new(items.Length, At)));
        return true;
    }
}
