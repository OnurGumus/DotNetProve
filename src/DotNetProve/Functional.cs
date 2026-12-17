using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

// Length and element at an arbitrary index describe the whole immutable
// list. Keep selects a subsequence for predicates without reindexing it.
sealed record ListV(Val Length, Func<Val, Val> At, Func<Val, Cond>? Keep = null)
{
    public (Val Head, ListV Tail, Cond Present)? Prefix { get; init; }
    public (Val Key, bool NonNullElements)? Field { get; init; }
    public IReadOnlyList<ListEntry>? Entries { get; init; }
    public RecordReads? Records { get; init; }
}
sealed record CaseV(Cond Second, Val? First, Val Other)
{
    public Val RequireFirst() => First ?? throw new Unsupported("missing first union payload");
}

sealed partial class Proof
{
    const string ListModule = "Microsoft.FSharp.Collections.ListModule";
    const string ValueOptionType = "Microsoft.FSharp.Core.FSharpValueOption`1";
    const string ResultType = "Microsoft.FSharp.Core.FSharpResult`2";
    static Val ZeroIndex => Smt.Const(0, 32);
    static Val OneIndex => Smt.Const(1, 32);
    static string[] FunctionalTypes(string type) => World.SplitArgs(type[(type.IndexOf('<') + 1)..^1]);

    Slot FunctionalScalar(string type)
    {
        CheckElementName(type);
        Slot slot = SlotOf(type);
        if (slot.Kind != 's' || IsStruct(slot) || slot.Number != NumberKind.Bits || slot.Bits > 64 || type.EndsWith('*'))
            throw new Unsupported("functional collection element of type " + type);
        return slot;
    }

    Val FunctionalInput(Slot slot, string name, bool required)
    {
        // Keep the three-character prefix used by InputName, but never
        // share SMT names with the in_ symbols of independent parameters.
        name = "fs_" + name[3..];
        var types = FunctionalTypes(slot.RequireType());
        Val Input(string field, string type)
        {
            field = "$2e$" + field;
            if (Primitive(type) == "String")
            {
                _stringInputs.Add(name + field);
                return StringOf(_s.Fresh(name + field, 32));
            }
            Slot s = FunctionalScalar(type);
            int bits = s.Type == "Boolean" ? 1 : s.Bits;
            Val v = _s.Fresh(name + field, bits);
            _inputs.Add((v.Smt, s, bits));
            return ReadScalar(v, s);
        }
        if (slot.Kind == 'l')
            return SymbolicList(slot, name, input: true, required);
        if (slot.Kind == 'p')
            return new Val("option", 0, null, Null: NullInput(name)) { Some = Input("Value", types[0]) };

        Cond second = _s.NonZero(Input("Tag", "Boolean"));
        return types.Length == 1
            ? Case(second, null, Input("Value", types[0]))
            : Case(second, Input("Ok", types[0]), Input("Error", types[1]));
    }

    Val SymbolicList(Slot slot, string name, bool input, bool required)
    {
        string item = FunctionalTypes(slot.RequireType())[0];
        Val length = _s.Fresh(name + "$2e$Length", 32);
        if (input) _inputs.Add((length.Smt, SlotOf("Int32"), 32));
        _s.Defs.Append($"(assert (bvsge {length.Smt} (_ bv0 32)))\n");
        bool record = ListRecord(item) && (input || ImmutableGraph(item));
        Slot? element = record ? null : FunctionalScalar(item);
        var reads = input && record && slot.NonNullElements ? new RecordReads(item) : null;
        int bits = element?.Type == "Boolean" ? 1 : element?.Bits ?? 32;
        _s.Defs.Append($"(declare-fun {name}_at ((_ BitVec 32)) (_ BitVec {bits}))\n");
        Val At(Val i)
        {
            Val raw = _s.Name($"({name}_at {i.Smt})", bits);
            if (element != null) return ReadScalar(raw, element);
            // A fresh wrapper may reference a caller allocation. The pool
            // only supplies pre-call children. Length alone is still safe.
            if (!input && !NumbersOnly(item))
                throw new Unsupported("a contracted list result with reference fields");
            Val record = RecordAt(raw, item, $"{name} {i.Smt}", input ? Cond.True : Cond.False, slot.NonNullElements);
            if (input) NoteListRead(name, "", item, length, i, record);
            reads?.Observe(i, record);
            return record;
        }
        return ListValue(new(length, At) { Records = reads }) with
            { Null = required ? null : input ? NullInput(name) : _s.NonZero(_s.Fresh(name + "_null", 1)) };
    }

    static Val Case(Cond second, Val? first, Val other) => new Val("case", 0, null) { Case = new(second, first, other) };

    Val CaseZero(string type) => CasePayload(type) is { Kind: 's' } scalar ? ZeroScalar(scalar) : NullLiteral;

    Val DefaultCase(string type)
    {
        var types = FunctionalTypes(type);
        return Case(Cond.False, types.Length == 1 ? null : CaseZero(types[0]),
            CaseZero(types[^1]));
    }

    Val JoinCases(Cond c, CaseV a, CaseV b)
        => Case(_s.Or(_s.And(c, a.Second), _s.And(_s.Not(c), b.Second)),
            a.First == null ? null : _s.Ite(c, a.First, b.RequireFirst()), _s.Ite(c, a.Other, b.Other));

    static Val ListValue(ListV list, ImmutableStack<Val>? items = null)
        => new Val("list", 0, null) { List = list, Items = items };

    static ListV Indexed(ListV? list) => list is { Keep: null } ? list
        : throw new Unsupported("indexing a filtered or unknown list");

    Val JoinLists(Cond c, ListV a, ListV b)
    {
        Indexed(a);
        Indexed(b);
        return ListValue(JoinListViews(c, a, b));
    }

    ListV Prepend(Val length, Val head, ListV tail, Cond present)
    {
        Val At(Val i)
        {
            var first = _s.And(present, _s.Not(_s.NonZero(i)));
            if (first.K == true) return head;
            var index = _s.Binary("bvsub", i, _s.FromCond(present));
            return _s.Ite(first, head, tail.At(index));
        }
        return new(length, At) { Prefix = (head, tail, present) };
    }

    ListV JoinListViews(Cond c, ListV a, ListV b)
    {
        if (ReferenceEquals(a, b)) return a;
        // An optional cons has one shared tail. Select the offset before
        // reading it, otherwise each join doubles the earlier reads.
        var length = _s.Ite(c, a.Length, b.Length);
        if (a.Prefix is { } x && ReferenceEquals(x.Tail, b))
            return Prepend(length, x.Head, b, _s.And(c, x.Present));
        if (b.Prefix is { } y && ReferenceEquals(y.Tail, a))
            return Prepend(length, y.Head, a, _s.And(_s.Not(c), y.Present));
        RecordReads? reads = null;
        if (a.Records is { } left && b.Records is { } right && left.Type == right.Type)
        {
            // Only observations from the chosen list constrain a later filter.
            if (ReferenceEquals(left, right)) reads = left;
            else
            {
                reads = new(left.Type);
                var other = _s.Not(c);
                left.Subscribe((i, x, present) => reads.Observe(i, x, _s.And(c, present)));
                right.Subscribe((i, x, present) => reads.Observe(i, x, _s.And(other, present)));
            }
        }
        return new(length, i => _s.Ite(c, a.At(i), b.At(i))) { Records = reads };
    }

    Cond FunctionalEqual(Val a, Val b, State st, Frame f)
    {
        Cond Same(Val x, Val y)
        {
            if (x.IsNullLiteral || y.IsNullLiteral || x.Span != null || y.Span != null)
                return StringsEqual(x, y, st.Mem, st.Path);
            if (x.Width <= 0 || x.Width != y.Width || x.Number != NumberKind.Bits || y.Number != NumberKind.Bits)
                throw new Unsupported("structural equality of non-integral elements");
            return _s.Compare("=", x, y);
        }
        if (a.IsNullLiteral || b.IsNullLiteral)
            return _s.And(Smt.NullOf(a), Smt.NullOf(b));
        if (a.Case is { } x && b.Case is { } y)
        {
            Cond first = _s.And(_s.Not(x.Second), _s.Not(y.Second));
            if (x.First != null) first = _s.And(first, Same(x.First, y.RequireFirst()));
            return _s.Or(first, _s.And(_s.And(x.Second, y.Second), Same(x.Other, y.Other)));
        }
        Cond bothNull = _s.And(Smt.NullOf(a), Smt.NullOf(b));
        Cond both = _s.And(_s.NonZero(a), _s.NonZero(b));
        Cond equal;
        if (a.Some != null && b.Some != null)
            equal = Same(a.Some, b.Some);
        else
        {
            ListV left = Indexed(a.List), right = Indexed(b.List);
            Cond lengths = Same(left.Length, right.Length);
            equal = _s.And(lengths, Quantify(ZeroIndex, left.Length, st, f, false, false,
                (i, _) => Same(left.At(i), right.At(i))));
        }
        return _s.Or(bothNull, _s.And(both, equal));
    }

    // A captured let mutable is a stable reference to a shared cell.
    // Keep its contents in path memory, so updates from either side of
    // a branch (or from inside a closure) reach every reader of the cell.
    const string CellType = "Microsoft.FSharp.Core.FSharpRef`1";
    Val NewCell(State st, string type, Val initial, Frame f, int pc)
    {
        Slot item = SlotOf(type) is { Kind: 'r', Type: not null } && IsSealed(type) && RecordState(type)
            ? new Slot(0, 32, false, 'o') { Type = type } : FunctionalScalar(type);
        int size = item.Bits / 8;
        var layout = new Layout(CellType + "<" + type + ">", size, false, [("contents", 0, item)]);
        var at = new RefV(_regions.Count, Smt.Const(0, 64));
        _regions.Add(new($"cell at {Where(f.Method, pc)}", Smt.Const((ulong)size, 64),
            IsObject: true, Logical: true, Fields: layout, Exact: true));
        st.Mem = st.Mem.SetItem(at.Mem, ZeroMem());
        WriteCell(st, at, item, initial, f, pc);
        return new("cell", 0, null, Ref: at);
    }

    void WriteCell(State st, RefV at, Slot item, Val value, Frame f, int pc)
    {
        if (item.Kind == 'o')
        {
            foreach (int region in ObjectRegions(value)) _escaped.Add(region);
            value = ObjectId(value) ?? throw new Unsupported("a cell holding an unknown object");
        }
        else value = StoreTo(value, item);
        Store(st, at, value, item.Bits / 8, f, pc, item);
    }

    bool FunctionalMember(Callee callee, string[] typeArgs, string[] methodArgs, State st, Frame f, int pc)
    {
        string key = Short(callee.Key);
        var stack = st.Stack;
        Val Pop() { var v = stack[^1]; stack.RemoveAt(stack.Count - 1); return v; }
        Val Receiver()
        {
            Val v = Pop();
            return v.Held is { } h ? h.IsArg ? st.Args[h.Index] : st.Locals[h.Index] : v;
        }
        void Guard(Cond ok, string message) => NumericGuard(st, ok, message, f, pc);
        void PushBool(Cond c) => stack.Add(_s.FromCond(c));
        if (callee.HasThis && callee.Key is CellType + "::get_contents()!0" or CellType + "::set_contents(!0)Void"
            && FSharpMember(callee) && typeArgs is [var cellItem])
        {
            Val? value = key == CellType + "::set_contents" ? Pop() : null;
            Val cell = Pop();
            if (cell.Ref is not { Offset.K: 0 } at || _regions[at.Mem].Fields is not { } layout
                || layout.Type != CellType + "<" + cellItem + ">" || Smt.NullOf(cell).K != false)
                throw new Unsupported("an unknown F# reference cell");
            Slot slot = layout.Fields[0].Slot;
            if (value != null) WriteCell(st, at, slot, value, f, pc);
            else stack.Add(slot.Kind == 'o' ? FieldObject(st, at, cellItem, Where(f.Method, pc)) : Load(st, at, slot, f, pc));
            return true;
        }
        if (TryCollectionQuantifier(callee, st, f, pc)) return true;
        if (key == "Microsoft.FSharp.Core.LanguagePrimitives::get_GenericEqualityComparer" && callee.ReferencedAssembly == "FSharp.Core")
        {
            stack.Add(new("generic equality", 0, null));
            return true;
        }
        if (key.EndsWith("::GenericEqualityIntrinsic", StringComparison.Ordinal) &&
            methodArgs.Length == 1 && TrySlotOf(methodArgs[0])?.Kind is 'l' or 'p' or 'V' &&
            callee.ReferencedAssembly == "FSharp.Core")
        {
            Val b = Pop(), a = Pop();
            PushBool(FunctionalEqual(a, b, st, f));
            return true;
        }
        int sep = key.IndexOf("::", StringComparison.Ordinal);
        if (sep < 0) return false;
        string owner = key[..sep], op = key[(sep + 2)..];
        // Debug builds can retain the FSharp.Core helpers that Release
        // lowers to a null check or a read of the union tag.
        if (callee.ReferencedAssembly == "FSharp.Core" && callee.Sig.ParameterTypes.Length == 1
            && callee.Sig.ReturnType == "Boolean" && !callee.HasThis)
        {
            if (owner == "Microsoft.FSharp.Core.OptionModule" && op is "IsSome" or "IsNone"
                || owner == OptionType && op is "get_IsSome" or "get_IsNone")
            {
                Cond empty = Smt.NullOf(Pop());
                PushBool(op is "IsNone" or "get_IsNone" ? empty : _s.Not(empty));
                return true;
            }
            if (owner == "Microsoft.FSharp.Core.ValueOption" && op is "IsSome" or "IsNone"
                || owner == "Microsoft.FSharp.Core.ResultModule" && op is "IsOk" or "IsError")
            {
                var value = Pop().Case ?? throw new Unsupported("an unknown result or value option");
                PushBool(op is "IsSome" or "IsError" ? value.Second : _s.Not(value.Second));
                return true;
            }
        }
        if (key == "Microsoft.FSharp.Core.Operators::op_Append") (owner, op) = (ListModule, "Append");
        if (owner is not (OptionType or ValueOptionType or ResultType or ListType or ListModule)) return false;
        if (callee.ReferencedAssembly != "FSharp.Core")
            throw new Unsupported("unrecognized functional member " + key);
        if (op == "Equals" && callee.Sig.ParameterTypes.Length == 2)
        {
            if (Pop().Smt != "generic equality") throw new Unsupported("custom structural comparer");
            Val other = Pop(), receiver = Receiver();
            Guard(_s.Not(Smt.NullOf(receiver)), "calls Equals of null");
            PushBool(FunctionalEqual(receiver, other, st, f));
            return true;
        }
        if (owner == OptionType)
        {
            if (op == "Some")
            {
                Allocates(st, "calls " + key, f, pc);
                stack.Add(new Val("option", 0, null) { Some = Pop() });
            }
            else if (op == "get_None") stack.Add(NullLiteral);
            else if (op == "get_Value")
            {
                Val option = Pop();
                Guard(_s.Not(Smt.NullOf(option)), "reads the value of None");
                if (option.Some != null) stack.Add(option.Some);
                else if (st.Path.K != false) throw new Unsupported("an unknown option");
            }
            else throw new Unsupported("option member " + op);
            return true;
        }
        if (owner is ValueOptionType or ResultType)
        {
            Val ZeroAt(int i) => CaseZero(typeArgs[i]);
            switch (op)
            {
                case "NewOk": stack.Add(Case(Cond.False, Pop(), ZeroAt(1))); break;
                case "NewError": stack.Add(Case(Cond.True, ZeroAt(0), Pop())); break;
                case "NewValueSome": stack.Add(Case(Cond.True, null, Pop())); break;
                case "get_ValueNone": stack.Add(Case(Cond.False, null, ZeroAt(0))); break;
                default:
                    var v = Receiver().Case ?? throw new Unsupported("an unknown result or value option");
                    switch (op)
                    {
                        case "get_Tag": case "get_IsValueSome": case "get_IsError": PushBool(v.Second); break;
                        case "get_IsOk": case "get_IsValueNone": PushBool(_s.Not(v.Second)); break;
                        case "get_Value":
                            Guard(v.Second, "reads the value of ValueNone");
                            stack.Add(v.Other); break;
                        case "get_Item": case "get_ErrorValue": stack.Add(_s.Ite(v.Second, v.Other, ZeroAt(typeArgs.Length - 1))); break;
                        case "get_ResultValue": stack.Add(_s.Ite(v.Second, ZeroAt(0), v.RequireFirst())); break;
                        default: throw new Unsupported("functional union member " + op);
                    }
                    break;
            }
            return true;
        }
        Val Length(Val x, Val y)
        {
            Val size = _s.Binary("bvadd", x, y);
            Guard(_s.Compare("bvsge", size, ZeroIndex), "list exceeds Int32 length");
            return size;
        }
        ListV? ReadList(Val value)
        {
            Guard(_s.Not(Smt.NullOf(value)), "reads a null list");
            return st.Path.K == false ? null : Indexed(value.List);
        }
        if (op is "get_Empty" or "Empty")
        {
            string elem = (owner == ListModule ? methodArgs : typeArgs)[0];
            stack.Add(ListValue(new(ZeroIndex, _ => CaseZero(elem)), ImmutableStack<Val>.Empty));
        }
        else if (op == "Cons")
        {
            Allocates(st, "calls " + key, f, pc);
            Val tail = Pop(), head = Pop();
            var xs = ReadList(tail);
            if (xs == null) return true;
            stack.Add(ListValue(Prepend(Length(xs.Length, OneIndex), head, xs, Cond.True), tail.Items?.Push(head)));
        }
        else if (op == "Append")
        {
            var ys = ReadList(Pop());
            if (ys == null) return true;
            var xs = ReadList(Pop());
            if (xs == null) return true;
            if (f.NoAlloc)
                Allocates(st, "calls " + key, f, pc, _s.Not(_s.And(_s.NonZero(xs.Length), _s.NonZero(ys.Length))));
            stack.Add(ListValue(new(Length(xs.Length, ys.Length), i =>
                _s.Ite(_s.Compare("bvult", i, xs.Length), xs.At(i), ys.At(_s.Binary("bvsub", i, xs.Length))))));
        }
        else
        {
            if (op is not ("get_Head" or "Head" or "TryHead" or "get_Tail" or "Tail" or "get_TailOrNull" or "get_HeadOrDefault"
                or "Reverse" or "get_Length" or "Length" or "IsEmpty" or "get_IsEmpty" or "get_Item" or "Item"))
                throw new Unsupported("list member " + op);
            Val? index = op == "get_Item" ? Pop() : null;
            var xs = ReadList(Pop());
            if (xs == null) return true;
            Cond nonempty = _s.NonZero(xs.Length);
            Val Last() => _s.Binary("bvsub", xs.Length, OneIndex);
            switch (op)
            {
                case "Length": case "get_Length": stack.Add(xs.Length); break;
                case "IsEmpty": case "get_IsEmpty": PushBool(_s.Not(nonempty)); break;
                case "Reverse":
                    if (f.NoAlloc)
                        Allocates(st, "calls " + key, f, pc, _s.Compare("bvule", xs.Length, OneIndex));
                    stack.Add(ListValue(new(xs.Length, i => xs.At(_s.Binary("bvsub", Last(), i)))));
                    break;
                case "Item": case "get_Item":
                    index ??= Pop();
                    Guard(_s.Compare("bvult", index, xs.Length), "indexes a list out of range");
                    stack.Add(xs.At(index)); break;
                case "TryHead":
                    Allocates(st, "calls " + key, f, pc, _s.Not(nonempty));
                    stack.Add(new Val("option", 0, null, Null: _s.Not(nonempty)) { Some = xs.At(ZeroIndex) });
                    break;
                case "get_TailOrNull": case "get_Tail": case "Tail":
                    if (op != "get_TailOrNull") Guard(nonempty, "takes the tail of an empty list");
                    stack.Add(ListValue(new(Last(), i => xs.At(_s.Binary("bvadd", i, OneIndex)))) with { Null = _s.Not(nonempty) });
                    break;
                default:
                    if (op != "get_HeadOrDefault") Guard(nonempty, "takes the head of an empty list");
                    if (st.Path.K != false)
                    {
                        Val head = xs.At(ZeroIndex);
                        stack.Add(op == "get_HeadOrDefault" ? _s.Ite(nonempty, head, CaseZero(typeArgs[0])) : head);
                    }
                    break;
            }
        }
        return true;
    }

    // In optimized F# the list predicates are often emitted as local loops.
    // Accept only the exact empty-case and tail step, with a pure expression
    // on the head and unchanged scalar arguments. The empty arm returns
    // a Boolean for forall/exists or calls indexNotFound for List.find.
    bool ListPredicateLoop(Callee c, string? recordType, out bool exists, out RecordLoop? recordLoop)
    {
        recordLoop = null;
        exists = false;
        if (c.Def is not { M.IsFSharp: true } fn || c.HasThis
            || !MethodName(c.Key).StartsWith("loop@", StringComparison.Ordinal)) return false;
        int last = c.Sig.ParameterTypes.Length - 1;
        if (last is < 0 or > 3 || !c.Sig.ParameterTypes[last].StartsWith(ListType + "<", StringComparison.Ordinal))
            return false;
        string item = FunctionalTypes(c.Sig.ParameterTypes[last])[0];
        if (recordType != null && item != recordType) return false;
        bool find = c.Sig.ReturnType != "Boolean";
        if (find)
        {
            if (c.Sig.ReturnType != item || !ListRecord(item)) return false;
            recordType = item;
        }
        Module m = fn.M;
        var md = m.R.GetMethodDefinition(fn.H);
        if (md.RelativeVirtualAddress == 0) return false;
        var il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
        bool Byte(int b) => il.RemainingBytes > 0 && il.ReadByte() == b;
        bool Op(ILOpCode op) => Byte((int)op);
        bool Call(string name)
        {
            if (!Op(ILOpCode.Call) || il.RemainingBytes < 4) return false;
            var call = world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()));
            return FSharpMember(call) && call.HasThis && Short(call.Key) == ListType + "::" + name;
        }
        int arg = (int)ILOpCode.Ldarg_0;
        if (!Byte(arg + last) || !Call("get_TailOrNull") || !Op(ILOpCode.Brfalse_s) || !Byte(2)
            || !Op(ILOpCode.Br_s) || !Byte(find ? 8 : 2)) return false;
        if (find)
        {
            if (!Byte(0xfe) || !Byte((int)ILOpCode.Tail & 0xff) || !Op(ILOpCode.Call) || il.RemainingBytes < 4)
                return false;
            var missing = world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()));
            if (!FSharpMember(missing) || missing.HasThis || missing.Key != ListModule + "::indexNotFound()!!0`1"
                || missing.MethodArgs is not [var result] || result != item) return false;
            exists = true;
        }
        else
        {
            if (il.RemainingBytes == 0) return false;
            var initial = (ILOpCode)il.ReadByte();
            if (initial is not (ILOpCode.Ldc_i4_0 or ILOpCode.Ldc_i4_1)) return false;
            exists = initial == ILOpCode.Ldc_i4_0;
        }
        if (!Op(ILOpCode.Ret) || !Byte(arg + last)) return false;
        // A constant predicate can eliminate the conditional entirely.
        // Accept just the direct head return or the unconditional tail step.
        if (find && last == 0 && il.RemainingBytes == 6)
        {
            if (!Call("get_HeadOrDefault") || !Op(ILOpCode.Ret)) return false;
            recordLoop = RecordLoop.ConstantFind(true);
            return true;
        }
        if (!Op(ILOpCode.Stloc_0) || !Op(ILOpCode.Ldloc_0) || !Call("get_TailOrNull")) return false;
        if (find && last == 0 && il.RemainingBytes == 4)
        {
            if (!Op(ILOpCode.Starg_s) || !Byte(0) || !Op(ILOpCode.Br_s) || il.ReadSByte() + il.Offset != 0)
                return false;
            recordLoop = RecordLoop.ConstantFind(false);
            return true;
        }
        if (!Op(ILOpCode.Stloc_1)) return false;
        // F# drops the head load when the predicate only uses a capture.
        int start = il.Offset;
        bool head = Op(ILOpCode.Ldloc_0);
        if (head)
        {
            if (!Call("get_HeadOrDefault") || !Op(ILOpCode.Stloc_2)) return false;
            start = il.Offset;
        }
        else if (recordType == null || find) return false;
        else il.Offset = start;
        // There must be one conditional branch to the other of two exits:
        // return the absorbing value, or recur on just the tail.
        while (il.RemainingBytes > 0)
        {
            int code = il.ReadByte();
            if (code == 0xfe && il.RemainingBytes > 0) code = 0xfe00 | il.ReadByte();
            var op = (ILOpCode)code;
            if (op is >= ILOpCode.Brfalse_s and <= ILOpCode.Blt_un_s)
            {
                if (il.RemainingBytes < 2) return false;
                int dest = il.ReadSByte() + il.Offset;
                var exit = find ? ILOpCode.Ldloc_2 : exists ? ILOpCode.Ldc_i4_1 : ILOpCode.Ldc_i4_0;
                bool ReturnValue() => Op(exit) && Op(ILOpCode.Ret);
                bool Step()
                {
                    for (int i = 0; i < last; i++)
                        if (!Byte(arg + i)) return false;
                    if (!Op(ILOpCode.Ldloc_1)) return false;
                    for (int i = last; i >= 0; i--)
                        if (!Op(ILOpCode.Starg_s) || !Byte(i)) return false;
                    return Op(ILOpCode.Br_s) && il.RemainingBytes > 0 && il.ReadSByte() + il.Offset == 0;
                }
                int end = il.Offset;
                bool jumpToStep = dest == end + 2;
                if (!(jumpToStep ? ReturnValue() && Step() : Step() && dest == il.Offset && ReturnValue())
                    || il.RemainingBytes != 0) return false;
                if (recordType != null)
                    recordLoop = new(start, end, head, jumpToStep == exists, find);
                return true;
            }
            // Recognize the loop boundary even for a boxed null check or
            // setter. RecordTest validates the body before any summary.
            if (!(code >= arg && code < arg + last || IlRules.PredicateInstruction((int)op)
                || recordType != null && op is ILOpCode.Ldfld or ILOpCode.Stfld or ILOpCode.Call
                || op == ILOpCode.Box && RecordState(item))) return false;
            if (OperandSize(op) > il.RemainingBytes) return false;
            il.Offset += OperandSize(op);
        }
        return false;
    }

    DelegateV PredicateDelegate(Val value)
    {
        if (value.Del is { } d) return d;
        if (value.Clo?.Type is { } type && world.Types.TryGetValue(type, out var def) && def is var (m, th))
        {
            var methods = m.R.GetTypeDefinition(th).GetMethods()
                .Where(h => m.R.GetString(m.R.GetMethodDefinition(h).Name) == "Invoke").ToArray();
            if (methods.Length == 1 && world.Resolve(m, methods[0]).Def is { } fn)
                return new(value, fn);
        }
        throw new Unsupported("a collection predicate not made here");
    }

    // A derived List<T> can reimplement IEnumerable<T>. Recognize the
    // runtime guard xs.GetType() == typeof(List<T>) and its negation.
    // The result belongs to the object, but only paths establishing
    // equality can use the backing storage for LINQ.
    readonly Dictionary<int, Cond> _exactLists = new();

    bool ListTypeTest(Module m, Val value, ref BlobReader rest, [System.Diagnostics.CodeAnalysis.NotNullWhen(true)] out Cond? result)
    {
        result = null;
        var r = rest;
        if (value.Ref is not { Offset.K: 0 } at || r.RemainingBytes < 15
            || r.ReadByte() != (byte)ILOpCode.Ldtoken) return false;
        string type = m.TypeName(MetadataTokens.EntityHandle(r.ReadInt32()));
        var region = _regions[at.Mem];
        if (region.Fields?.Type != type || ListElem(type) == null || r.ReadByte() != (byte)ILOpCode.Call)
            return false;
        var fromHandle = world.Resolve(m, MetadataTokens.EntityHandle(r.ReadInt32()));
        if (fromHandle.HasThis || fromHandle.Key != "System.Type::GetTypeFromHandle(System.RuntimeTypeHandle)System.Type"
            || r.ReadByte() != (byte)ILOpCode.Call) return false;
        var compare = world.Resolve(m, MetadataTokens.EntityHandle(r.ReadInt32()));
        bool equal = compare.Key == "System.Type::op_Equality(System.Type,System.Type)Boolean";
        if (compare.HasThis || !equal && compare.Key != "System.Type::op_Inequality(System.Type,System.Type)Boolean")
            return false;
        RequireFrameworkMember(fromHandle);
        RequireFrameworkMember(compare);
        if (region.Exact) result = Cond.True;
        else if (!_exactLists.TryGetValue(at.Mem, out result))
            _exactLists[at.Mem] = result = _s.FreshBool($"exact_list{at.Mem}");
        if (!equal) result = _s.Not(result);
        rest.Offset = r.Offset;
        return true;
    }

    ListV MutableListItems(State st, Val source, string type, string member)
    {
        Slot element = FunctionalScalar(type);
        if (source.Ref is not { Offset.K: 0 } at || _regions[at.Mem].Fields?.Type != ListPrefix + type + ">")
            throw new Unsupported("LINQ on an unknown sequence");
        if (!ExactList(st, at.Mem))
            throw new Unsupported("LINQ requires an exact List<T> to rule out custom enumeration");
        SpanV items = ListElements(st, at.Mem, element.Bits / 8, member);
        return new(items.Length, i => ReadScalar(ElementOf(st, items, i), element));
    }

    bool TryCollectionQuantifier(Callee c, State st, Frame f, int pc)
    {
        string key = Short(c.Key);
        string? recordType = st.Stack.Count == 0 ? null : st.Stack[^1].List?.Records?.Type;
        bool loop = ListPredicateLoop(c, recordType, out bool exists, out var recordLoop);
        bool linq = LinqPredicate(c) || c.ReferencedAssembly == "System.Linq" && c.Key == Linq + "Any(" + LinqSource + ")Boolean`1";
        if (linq)
        {
            // ArrayPredicate handles the array overload and null receivers.
            Val sequence = st.Stack[^c.Sig.ParameterTypes.Length];
            if (sequence.List == null && !(sequence.Ref is { Offset.K: 0 } at
                && _regions[at.Mem].Fields?.Type.StartsWith(ListPrefix, StringComparison.Ordinal) == true)) return false;
        }
        bool filter = key == ListModule + "::Filter";
        bool find = recordLoop?.Find == true || c.Key is ListFindCall or ListTryFindCall &&
            FSharpMember(c) && !c.HasThis && c.MethodArgs is [var element] && ListRecord(element);
        if (!loop && !linq && !find && !(c.ReferencedAssembly == "FSharp.Core" &&
            (filter || key is ListModule + "::ForAll" or ListModule + "::Exists"))) return false;
        if (_indices.Count != 0) throw new Unsupported("nested collection predicates");
        var stack = st.Stack;
        int n = c.Sig.ParameterTypes.Length;
        var args = stack.GetRange(stack.Count - n, n).ToArray();
        stack.RemoveRange(stack.Count - n, n);
        Val source = linq ? args[0] : args[^1];
        NumericGuard(st, _s.Not(Smt.NullOf(source)), "enumerates a null collection", f, pc);
        if (st.Path.K == false) return true;
        ListV list;
        if (source.List != null)
            list = source.List;
        else if (linq)
        {
            list = MutableListItems(st, source, Subst(c.MethodArgs[0], f.TypeArgs),
                n == 1 ? "get_Count" : MethodName(c.Key));
        }
        else throw new Unsupported("a predicate over an unknown list");
        // Filtering can build fresh list cells. LINQ can also allocate
        // an enumerator when the source is an F# list.
        if (f.NoAlloc)
        {
            if (linq && source.List != null) Allocates(st, "calls " + key, f, pc);
            else if (filter) Allocates(st, "calls " + key, f, pc, _s.Not(_s.NonZero(list.Length)));
        }
        if (linq && n == 1)
        {
            stack.Add(_s.FromCond(_s.NonZero(Indexed(list).Length)));
            return true;
        }
        if (linq && args[1].IsNullLiteral)
        {
            NumericGuard(st, Cond.False, "calls " + key + " with a null predicate", f, pc);
            return true;
        }
        DelegateV? d = loop ? null : PredicateDelegate(linq ? args[1] : args[0]);
        if (!loop)
        {
            exists = find || filter || key.EndsWith("::Exists", StringComparison.Ordinal) || key.EndsWith("::Any", StringComparison.Ordinal);
            RequireReadOnlyPredicate(d!.Fn, "a collection predicate that writes memory");
        }
        if (find || list is { Records: not null, Keep: null } && !filter && !linq &&
            (recordLoop != null || RecordPredicateCall(c, list.Records.Type)))
        {
            string type = find ? (loop ? c.Sig.ReturnType : c.MethodArgs[0]) : list.Records!.Type;
            var target = loop ? c : FunctionTarget(args[0], [type, "Boolean"]);
            var test = RecordTest(target, type, st.Mem, args, recordLoop, out bool readsRecord)
                ?? throw new Unsupported("an unsupported F# record list predicate");
            var (found, item) = ScanRecords(Indexed(list), type, exists ? test : x => _s.Not(test(x)),
                readsRecord, find, st, f, pc);
            if (!find) stack.Add(_s.FromCond(exists ? found : _s.Not(found)));
            else if (c.Key == ListTryFindCall)
            {
                Allocates(st, "calls " + key, f, pc, _s.Not(found));
                stack.Add(new Val("option", 0, null, Null: _s.Not(found)) { Some = item });
            }
            else
            {
                NumericGuard(st, found, "List.find has no matching element", f, pc,
                    "System.Collections.Generic.KeyNotFoundException");
                if (st.Path.K != false) stack.Add(item);
            }
            return true;
        }
        string? selector = null;
        Cond result = Quantify(ZeroIndex, list.Length, st, f, exists, !filter, (i, range) =>
        {
            selector = "each_" + i.Smt;
            Cond selected = list.Keep?.Invoke(i) ?? Cond.True;
            Val item = list.At(i);
            var active = _s.And(range, selected);
            Cond holds;
            if (loop)
            {
                var inputs = (Val[])args.Clone();
                inputs[^1] = ListValue(new(OneIndex, _ => item));
                holds = PredicateResult(Run(c.RequireDefinition(), inputs, [], active, st.Mem, checks: f.ChecksAt(pc)));
            }
            else holds = Predicate(d!, item, active, st, f);
            return exists ? holds : _s.Or(_s.Not(selected), holds);
        }, filter: filter);
        // each_q includes the old selection and the predicate, evaluated
        // with the memory at the filter call, even if the result is unused.
        stack.Add(filter ? ListValue(list with { Keep = i => _s.Name($"({selector} {i.Smt})") }) : _s.FromCond(result));
        return true;
    }
}
