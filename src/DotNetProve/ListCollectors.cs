sealed partial class Proof
{
    const string CollectorType = "Microsoft.FSharp.Core.CompilerServices.ListCollector`1";
    const string CollectorAdd = CollectorType + "::Add(!0)Void";
    const string CollectorClose = CollectorType + "::Close()" + ListType + "<!0>";

    // The reversed prefix is private to a local collector. Prepend keeps
    // conditional yields sharing their old tail at control-flow joins.
    static Val EmptyCollector() => ListValue(new(ZeroIndex, _ => ZeroIndex));

    bool CollectorCall(Callee call, string[] types, State st, Frame f, int pc)
    {
        if (call.Key is not (CollectorAdd or CollectorClose) || !call.HasThis ||
            !FSharpMember(call) || types is not [var type]) return false;
        bool add = call.Key == CollectorAdd;
        var receiver = st.Stack[^(add ? 2 : 1)];
        if (receiver.Held is not { IsArg: false, Index: var local } ||
            f.LocalSlots[local] is not { Kind: 'Y', Type: var owner } ||
            owner != CollectorType + "<" + type + ">")
            throw new Unsupported("a non-local F# list collector");
        CheckElementName(type);
        bool record = ReferenceListElement(type);
        if (!record && !PrimitiveRules.Integral(Primitive(type)))
            throw new Unsupported("an F# list collector of " + type);
        var prefix = Indexed(st.Locals[local].List);
        if (add)
        {
            var item = PopNumber(st);
            PopNumber(st);
            if (Allocates(st, "yields an F# list element", f, pc))
            {
                st.Path = Cond.False;
                return true;
            }
            var value = record ? ObjectId(item) ?? throw new Unsupported("an unresolved yielded record")
                : StoreTo(item, SlotOf(type));
            var length = _s.Binary("bvadd", prefix.Length, OneIndex);
            NumericGuard(st, _s.Compare("bvsge", length, ZeroIndex), "list exceeds Int32 length", f, pc);
            st.Locals[local] = ListValue(Prepend(length, value, prefix, Cond.True));
        }
        else
        {
            PopNumber(st);
            st.Locals[local] = EmptyCollector();
            var last = _s.Binary("bvsub", prefix.Length, OneIndex);
            Val At(Val i)
            {
                var value = prefix.At(_s.Binary("bvsub", last, i));
                return record ? RecordAt(value, type, "yield " + value.Smt, Cond.False, required: false) : value;
            }
            st.Stack.Add(ListValue(new(prefix.Length, At)));
        }
        return true;
    }
}
