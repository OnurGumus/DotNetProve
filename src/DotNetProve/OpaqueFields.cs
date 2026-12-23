using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

// A class can hold objects no model describes (a Queue<T>, a client, a
// function). Such a field is some object of its type. A method can ignore it,
// copy the class's other fields around it, and in an async call-site check use
// the few collection calls below. Anything else on it is still refused.
sealed partial class Proof
{
    readonly HashSet<string> _opaqueTypes = [];
    // Those a constructor being checked takes as parameters.
    readonly HashSet<string> _keptParameters = [];

    // Classes of the framework, never a base of a modelled object's type
    // unless that type derives from one.
    static readonly string[] CollectionTypes =
    [
        QueueType, StackType, DictionaryType, HashSetType, "System.Collections.Generic.List`1",
        "System.Collections.Generic.LinkedList`1", "System.Collections.Generic.PriorityQueue`2",
        "System.Collections.Generic.SortedDictionary`2", "System.Collections.Generic.SortedSet`1",
        "System.Collections.Concurrent.ConcurrentDictionary`2", "System.Collections.Concurrent.ConcurrentQueue`1"
    ];

    static bool Collection(string type) => type.IndexOf('<') is > 0 and int at && CollectionTypes.Contains(type[..at]);

    // A signature marks the structs in it, also those of types not read.
    static bool Reference(string type, HashSet<string> structs) =>
        !(type.EndsWith('&') || type.EndsWith('*') || type.EndsWith(']') || type.StartsWith('!') || type == "fnptr"
            || structs.Contains(OpenName(type)));

    // A type we read, or one of F#'s own data types (Choice, a list), is
    // refused for a reason of its own.
    bool UnmodelledClass(string type, HashSet<string> structs) => Reference(type, structs)
        && (HoldsFunction(type) || Collection(type)
            || !world.Types.ContainsKey(OpenName(type)) && !type.StartsWith("Microsoft.FSharp.", StringComparison.Ordinal));

    static bool HoldsFunction(string type) => type.StartsWith("Microsoft.FSharp.Core.FSharpFunc`2<", StringComparison.Ordinal);

    Slot? OpaqueField(Module m, FieldDefinitionHandle h, string owner)
    {
        if (RecordState(owner)) return null;
        var fd = m.R.GetFieldDefinition(h);
        var structs = new HashSet<string>();
        string type = fd.DecodeSignature(new TypeText(m, structs: structs), null);
        if (!UnmodelledClass(type, structs)) return null;
        _opaqueTypes.Add(type);
        byte nullness = m.FieldNullness(h);
        // F# sets a let-bound field once, in the constructor. One that only
        // ever takes a new object is not null, whatever the build annotates.
        if (nullness == 0 && m.IsFSharp && !SettableElsewhere(owner + "::" + m.R.GetString(fd.Name))) nullness = 1;
        return new Slot(0, 32, false, 'o') { Type = type, Nullness = nullness, Opaque = true };
    }

    bool SettableElsewhere(string field) =>
        world.StoredOutsideCtors.Contains(field) || world.StoredExisting.Contains(field);

    // A constructor may be handed such an object and only keep it. It may
    // also be of a class we read but can't lay out, such as HttpClient.
    Slot ConstructorSlot(MethodRef ctor, string type)
    {
        try
        {
            var slot = SlotOf(type);
            if (slot is { Kind: 'r', Type: { } held } && !type.EndsWith('&')) LayoutOf(held);
            if (!HoldsFunction(type)) return slot;
        }
        catch (Unsupported) { }
        var structs = new HashSet<string>();
        ctor.M.R.GetMethodDefinition(ctor.H).DecodeSignature(new TypeText(ctor.M, structs: structs), null);
        // Asked again, so its own reason is reported.
        if (!Reference(type, structs)) return SlotOf(type);
        _opaqueTypes.Add(type);
        _keptParameters.Add(type);
        return SlotOf(type);
    }

    // Can an object of type `own` be one of `type`, when one is opaque? Null
    // when neither is.
    bool? OpaqueCanBe(string own, string type)
    {
        bool from = _opaqueTypes.Contains(own), to = _opaqueTypes.Contains(type);
        if (!from && !to) return null;
        if (own == type || type == "System.Object") return true;
        if (Collection(own) && (to ? Collection(type) : ClassHere(type))) return false;
        if (Collection(type) && !from && !Derives(own, type)) return false;
        throw new Unsupported($"a reference of type {type} that may be a {own}");
    }

    bool ClassHere(string type) => world.Types.TryGetValue(type, out var def) && def is var (m, h)
        && (m.R.GetTypeDefinition(h).Attributes & TypeAttributes.Interface) == 0;

    // `field = new Queue<T>()`: an object nothing else refers to yet.
    bool NewOpaqueField(Callee callee, State st, Frame f, BlobReader next)
    {
        if (callee.Sig.ParameterTypes.Length != 0 || callee.TypeArgs.Length == 0 || f.NoAlloc || next.RemainingBytes < 5
            || (ILOpCode)next.ReadByte() != ILOpCode.Stfld) return false;
        string type = callee.Key[..callee.Key.IndexOf("::", StringComparison.Ordinal)]
            + "<" + string.Join(",", callee.TypeArgs.Select(t => Subst(t, f.TypeArgs))) + ">";
        if (!Collection(type) || ClosureModelled(FieldOwner(FieldName(f.Method.M, next.ReadInt32())))) return false;
        next.Offset -= 4;
        if (!Field(f.Method.M, next.ReadInt32()).Slot.Opaque) return false;
        RequireFrameworkMember(callee);
        _regions.Add(new("new " + TypeShort(type), Smt.Const(0, 64), IsObject: true, Logical: true, Fields: LayoutOf(type), Exact: true));
        st.Mem = st.Mem.SetItem(_regions.Count - 1, ZeroMem());
        st.Stack.Add(new("object", 0, null, Ref: new(_regions.Count - 1, Smt.Const(0, 64))));
        return true;
    }

    // Loading a field that is never null, read as such only here: a method
    // that ignores the field doesn't depend on its constructor.
    void AssumeOpaqueField(Val value, Slot slot, string owner)
    {
        if (!slot.Opaque || slot.Nullness != 1 || _initializing >= 0) return;
        AssumesInitialized.Add(owner);
        if (Smt.NullOf(value) is { K: not false } isNull)
            AssumeNot(isNull);
    }

    void AssumeNot(Cond c)
    {
        // Naming the negation may add a definition of its own first.
        string not = _s.Not(c).Smt;
        _s.Defs.Append($"(assert {not})\n");
    }

    // Calls on an opaque collection in an async call-site check. Its contents
    // are unknown, so a result is any value. No modelled memory changes, but
    // an object put in may come out again.
    bool OpaqueCollectionCall(Callee callee, State st, Frame f, int pc, Func<Val, string, bool> notNull)
    {
        if (!_awaits || callee.TypeArgs.Length == 0 || !callee.HasThis) return false;
        string member = callee.Key;
        bool mayThrow = member == QueueType + "::Dequeue()!0" || member == DictionaryType + "::set_Item(!0,!1)Void";
        if (!mayThrow && member != QueueType + "::Enqueue(!0)Void" && member != QueueType + "::get_Count()Int32") return false;
        int count = callee.Sig.ParameterTypes.Length;
        if (st.Stack[^(count + 1)] is not { } receiver || Smt.NullOf(receiver).K != true
            && !ObjectRegions(receiver).Any(r => _regions[r].Fields is { } l && _opaqueTypes.Contains(l.Type)))
            return false;
        RequireFrameworkMember(callee);
        var given = st.Stack.GetRange(st.Stack.Count - count, count);
        st.Stack.RemoveRange(st.Stack.Count - count - 1, count + 1);
        if (!notNull(receiver, "calls " + Short(member)[(Short(member).IndexOf("::", StringComparison.Ordinal) + 2)..]))
        {
            st.Path = Cond.False;
            return true;
        }
        // Dequeue takes an F# element as never null, so none may go in.
        if (member == QueueType + "::Enqueue(!0)Void" && NeverNullInFSharp(f.Method.M, Subst(callee.TypeArgs[0], f.TypeArgs))
            && Smt.NullOf(given[0]) is { K: not false } empty)
            Oblige(st, _s.Not(empty), "enqueues null", f.Method, pc);
        foreach (var value in given)
            foreach (int r in ObjectRegions(value))
                if (!_regions[r].PreExisting) _escaped.Add(r);
        if (mayThrow)
        {
            // An empty queue, a null key or a comparer's own code. Report the
            // proof as conditional on this call instead of guessing.
            Cond returns = _s.FreshBool($"returns{_results++}");
            Trust(new(f.Method, pc, Short(member) + " returns normally", Clause: "normal return of " + Short(member)), st, returns);
            st.Path = _s.And(st.Path, returns);
        }
        if (callee.Sig.ReturnType == "Void") return true;
        bool element = callee.Sig.ReturnType == "!0";
        string type = element ? Subst(callee.TypeArgs[0], f.TypeArgs) : callee.Sig.ReturnType;
        var slot = TrySlotOf(type);
        bool required = element && NeverNullInFSharp(f.Method.M, type);
        // C# keeps `T` or `T?` on the field, not here.
        if (element && slot is not { Kind: 's' } && !required && !(f.Method.M.IsFSharp && slot?.Kind == 't'))
            throw new Unsupported($"an element of a queue of {type}, which may be null");
        var result = FreshResult(type) ?? throw new Unsupported("an element of a queue of " + type);
        if (required && Smt.NullOf(result) is { K: not false } none)
            AssumeNot(none);
        st.Stack.Add(result);
        return true;
    }
}
