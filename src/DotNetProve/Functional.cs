using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

// Length and element at an arbitrary index describe the whole immutable
// list. Keep selects a subsequence for predicates without reindexing it.
sealed record ListV(Val Length, Func<Val, Val> At, Func<Val, Cond> Keep = null);
sealed record CaseV(Cond Second, Val First, Val Other);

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
        var types = FunctionalTypes(slot.Type);
        Val Input(string field, string type)
        {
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
        {
            Slot element = FunctionalScalar(types[0]);
            int bits = element.Type == "Boolean" ? 1 : element.Bits;
            Val length = Input("_Length", "Int32");
            _s.Defs.Append($"(assert (bvsge {length.Smt} (_ bv0 32)))\n");
            _s.Defs.Append($"(declare-fun {name}_at ((_ BitVec 32)) (_ BitVec {bits}))\n");
            return ListValue(new(length, i => ReadScalar(_s.Name($"({name}_at {i.Smt})", bits), element)))
                with { Null = required ? null : NullInput(name) };
        }
        if (slot.Kind == 'p')
            return new Val("option", 0, null, Null: NullInput(name)) { Some = Input("_Value", types[0]) };

        Cond second = _s.NonZero(Input("_Tag", "Boolean"));
        return types.Length == 1
            ? Case(second, null, Input("_Value", types[0]))
            : Case(second, Input("_Ok", types[0]), Input("_Error", types[1]));
    }

    static Val Case(Cond second, Val first, Val other) => new Val("case", 0, null) { Case = new(second, first, other) };

    Val CaseZero(string type) => Primitive(type) == "String" ? NullLiteral : ZeroScalar(FunctionalScalar(type));

    Val DefaultCase(string type)
    {
        var types = FunctionalTypes(type);
        return Case(Cond.False, types.Length == 1 ? null : CaseZero(types[0]),
            CaseZero(types[^1]));
    }

    Val JoinCases(Cond c, CaseV a, CaseV b)
        => Case(_s.Or(_s.And(c, a.Second), _s.And(_s.Not(c), b.Second)),
            a.First == null ? null : _s.Ite(c, a.First, b.First), _s.Ite(c, a.Other, b.Other));

    static Val ListValue(ListV list, ImmutableStack<Val> items = null)
        => new Val("list", 0, null) { List = list, Items = items };

    static ListV Indexed(ListV list) => list is { Keep: null } ? list
        : throw new Unsupported("indexing a filtered or unknown list");

    Val JoinLists(Cond c, ListV a, ListV b)
    {
        Indexed(a);
        Indexed(b);
        return ListValue(new(_s.Ite(c, a.Length, b.Length), i => _s.Ite(c, a.At(i), b.At(i))));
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
            if (x.First != null) first = _s.And(first, Same(x.First, y.First));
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
            equal = _s.And(lengths, Quantify(ZeroIndex, left.Length, st, f, false,
                (i, _) => Same(left.At(i), right.At(i))));
        }
        return _s.Or(bothNull, _s.And(both, equal));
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
        if (TryCollectionQuantifier(callee, st, f, pc)) return true;
        if (key == "Microsoft.FSharp.Core.FSharpFunc`2::.ctor" && callee.ReferencedAssembly == "FSharp.Core"
            && stack[^1].Clo != null && ClosureModelled(DeclaringType(f.Method)))
        {
            Pop();
            return true;
        }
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
            if (op == "Some") stack.Add(new Val("option", 0, null) { Some = Pop() });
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
                        case "get_ResultValue": stack.Add(_s.Ite(v.Second, ZeroAt(0), v.First)); break;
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
        ListV ReadList(Val value)
        {
            Guard(_s.Not(Smt.NullOf(value)), "reads a null list");
            return Indexed(value.List);
        }
        if (op is "get_Empty" or "Empty")
        {
            string elem = (owner == ListModule ? methodArgs : typeArgs)[0];
            stack.Add(ListValue(new(ZeroIndex, _ => CaseZero(elem)), ImmutableStack<Val>.Empty));
        }
        else if (op == "Cons")
        {
            Val tail = Pop(), head = Pop();
            var xs = ReadList(tail);
            stack.Add(ListValue(new(Length(xs.Length, OneIndex), i =>
                _s.Ite(_s.NonZero(i), xs.At(_s.Binary("bvsub", i, OneIndex)), head)), tail.Items?.Push(head)));
        }
        else if (op == "Append")
        {
            var ys = ReadList(Pop());
            var xs = ReadList(Pop());
            stack.Add(ListValue(new(Length(xs.Length, ys.Length), i =>
                _s.Ite(_s.Compare("bvult", i, xs.Length), xs.At(i), ys.At(_s.Binary("bvsub", i, xs.Length))))));
        }
        else
        {
            if (op is not ("get_Head" or "Head" or "TryHead" or "get_Tail" or "Tail" or "get_TailOrNull" or "get_HeadOrDefault"
                or "Reverse" or "get_Length" or "Length" or "IsEmpty" or "get_IsEmpty" or "get_Item" or "Item"))
                throw new Unsupported("list member " + op);
            Val index = op == "get_Item" ? Pop() : null;
            var xs = ReadList(Pop());
            Cond nonempty = _s.NonZero(xs.Length);
            Val Last() => _s.Binary("bvsub", xs.Length, OneIndex);
            switch (op)
            {
                case "Length": case "get_Length": stack.Add(xs.Length); break;
                case "IsEmpty": case "get_IsEmpty": PushBool(_s.Not(nonempty)); break;
                case "Reverse": stack.Add(ListValue(new(xs.Length, i => xs.At(_s.Binary("bvsub", Last(), i))))); break;
                case "Item": case "get_Item":
                    index ??= Pop();
                    Guard(_s.Compare("bvult", index, xs.Length), "indexes a list out of range");
                    stack.Add(xs.At(index)); break;
                case "TryHead":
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
    // on the head and unchanged scalar arguments. On a singleton this loop
    // computes the predicate. Its empty result selects conjunction or disjunction.
    bool ListPredicateLoop(Callee c, out bool exists)
    {
        exists = false;
        if (c.Def is not { M.IsFSharp: true } fn || c.HasThis || c.Sig.ReturnType != "Boolean"
            || !MethodName(c.Key).StartsWith("loop@", StringComparison.Ordinal)) return false;
        int last = c.Sig.ParameterTypes.Length - 1;
        if (last is < 0 or > 3 || !c.Sig.ParameterTypes[last].StartsWith(ListType + "<", StringComparison.Ordinal))
            return false;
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
            return call.ReferencedAssembly == "FSharp.Core" && Short(call.Key) == ListType + "::" + name;
        }
        int arg = (int)ILOpCode.Ldarg_0;
        if (!Byte(arg + last) || !Call("get_TailOrNull") || !Op(ILOpCode.Brfalse_s) || !Byte(2)
            || !Op(ILOpCode.Br_s) || !Byte(2)) return false;
        if (il.RemainingBytes == 0) return false;
        var initial = (ILOpCode)il.ReadByte();
        if (initial is not (ILOpCode.Ldc_i4_0 or ILOpCode.Ldc_i4_1)) return false;
        exists = initial == ILOpCode.Ldc_i4_0;
        if (!Op(ILOpCode.Ret) || !Byte(arg + last) || !Op(ILOpCode.Stloc_0) || !Op(ILOpCode.Ldloc_0)
            || !Call("get_TailOrNull") || !Op(ILOpCode.Stloc_1) || !Op(ILOpCode.Ldloc_0)
            || !Call("get_HeadOrDefault") || !Op(ILOpCode.Stloc_2)) return false;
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
                bool absorbing = exists;
                bool ReturnValue() => Op(absorbing ? ILOpCode.Ldc_i4_1 : ILOpCode.Ldc_i4_0) && Op(ILOpCode.Ret);
                bool Step()
                {
                    for (int i = 0; i < last; i++)
                        if (!Byte(arg + i)) return false;
                    if (!Op(ILOpCode.Ldloc_1)) return false;
                    for (int i = last; i >= 0; i--)
                        if (!Op(ILOpCode.Starg_s) || !Byte(i)) return false;
                    return Op(ILOpCode.Br_s) && il.RemainingBytes > 0 && il.ReadSByte() + il.Offset == 0;
                }
                return (dest == il.Offset + 2 ? ReturnValue() && Step() : Step() && dest == il.Offset && ReturnValue())
                    && il.RemainingBytes == 0;
            }
            if (!(code >= arg && code < arg + last || op is ILOpCode.Ldloc_2 or ILOpCode.Nop
                or >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i8 or >= ILOpCode.Add and <= ILOpCode.Not
                or >= ILOpCode.Ceq and <= ILOpCode.Clt_un)) return false;
            if (OperandSize(op) > il.RemainingBytes) return false;
            il.Offset += OperandSize(op);
        }
        return false;
    }

    DelegateV PredicateDelegate(Val value)
    {
        if (value.Del is { } d) return d;
        if (value.ClosureType is { } type && world.Types.TryGetValue(type, out var def) && def is var (m, th))
        {
            var methods = m.R.GetTypeDefinition(th).GetMethods()
                .Where(h => m.R.GetString(m.R.GetMethodDefinition(h).Name) == "Invoke").ToArray();
            if (methods.Length == 1 && world.Resolve(m, methods[0]).Def is { } fn)
                return new(value, fn);
        }
        throw new Unsupported("a collection predicate not made here");
    }

    bool TryCollectionQuantifier(Callee c, State st, Frame f, int pc)
    {
        string key = Short(c.Key);
        bool loop = ListPredicateLoop(c, out bool exists);
        bool linq = key is "System.Linq.Enumerable::All" or "System.Linq.Enumerable::Any"
            && c.ReferencedAssembly == "System.Linq" && c.MethodArgs.Length == 1
            && (c.Sig.ParameterTypes.Length == 2 || key.EndsWith("::Any", StringComparison.Ordinal) && c.Sig.ParameterTypes.Length == 1);
        bool filter = key == ListModule + "::Filter";
        if (!loop && !linq && !(c.ReferencedAssembly == "FSharp.Core" &&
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
            string type = Subst(c.MethodArgs[0], f.TypeArgs);
            Slot element = FunctionalScalar(type);
            SpanV elements;
            if (source.Span != null && source.Smt == "array")
                elements = source.Span;
            else if (source.Ref is { Offset.K: 0 } at && _regions[at.Mem].Fields?.Type == ListPrefix + type + ">")
                elements = ListElements(st, at.Mem, element.Bits / 8);
            else throw new Unsupported("a predicate over an unknown sequence");
            if (elements.ElemBytes * 8 != element.Bits) throw new Unsupported("an incompatible LINQ element type");
            list = new(elements.Length, i => ReadScalar(ElementOf(st, elements, i), element));
        }
        else throw new Unsupported("a predicate over an unknown list");
        if (linq && n == 1)
        {
            stack.Add(_s.FromCond(_s.NonZero(Indexed(list).Length)));
            return true;
        }
        DelegateV d = loop ? null : PredicateDelegate(linq ? args[1] : args[0]);
        if (!loop)
        {
            exists = filter || key.EndsWith("::Exists", StringComparison.Ordinal) || key.EndsWith("::Any", StringComparison.Ordinal);
            if (WritesMemory(d.Fn)) throw new Unsupported("a collection predicate that writes memory");
        }
        string selector = null;
        Cond result = Quantify(ZeroIndex, list.Length, st, f, exists, (i, range) =>
        {
            selector = "each_" + i.Smt;
            Cond selected = list.Keep?.Invoke(i) ?? Cond.True;
            Val item = list.At(i);
            Val[] inputs;
            if (loop)
            {
                inputs = (Val[])args.Clone();
                inputs[^1] = ListValue(new(OneIndex, _ => item));
            }
            else inputs = d.Target == null ? [item] : [d.Target, item];
            Cond holds = PredicateResult(Run(loop ? c.Def : d.Fn, inputs, [], _s.And(range, selected), st.Mem));
            return exists ? holds : _s.Or(_s.Not(selected), holds);
        });
        // each_q includes the old selection and the predicate, evaluated
        // with the memory at the filter call, even if the result is unused.
        stack.Add(filter ? ListValue(list with { Keep = i => _s.Name($"({selector} {i.Smt})") }) : _s.FromCond(result));
        return true;
    }

    // Roslyn caches non-capturing lambdas. At the one store site, either
    // the cache holds this same delegate or the following IL constructs it.
    Val CachedPredicate(Module m, int token, ref BlobReader reader)
    {
        string field = FieldName(m, token);
        if (!field.Contains("<>c::<>9__", StringComparison.Ordinal) || world.MultipleStaticStores.Contains(field)
            || reader.RemainingBytes < 31 || MetadataTokens.EntityHandle(token).Kind != HandleKind.FieldDefinition)
            return null;
        var fd = m.R.GetFieldDefinition((FieldDefinitionHandle)MetadataTokens.EntityHandle(token));
        var th = fd.GetDeclaringType();
        if (!FunctionCache(m, th, m.TypeName(th)) || !m.Has(m.R.GetTypeDefinition(th).GetCustomAttributes(), "CompilerGeneratedAttribute")
            || SettableOutside(m, fd) || Statics(m, th) is not { } fields || fields.ContainsKey(field))
            return null;
        var il = reader;
        bool Op(ILOpCode op) => il.ReadByte() == (byte)op;
        if (!Op(ILOpCode.Dup) || !Op(ILOpCode.Brtrue_s)) return null;
        int end = il.ReadSByte() + il.Offset;
        if (!Op(ILOpCode.Pop) || !Op(ILOpCode.Ldsfld)) return null;
        string target = FieldName(m, il.ReadInt32());
        if (target != m.TypeName(th) + "::<>9" || world.StoredStatics.Contains(target)
            || !fields.TryGetValue(target, out var self) || self.Ref == null
            || il.ReadByte() != 0xfe || il.ReadByte() != ((int)ILOpCode.Ldftn & 255)) return null;
        var fn = world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()));
        if (fn.Def == null || !fn.HasThis || DeclaringType(fn.Def) != m.TypeName(th) || !Op(ILOpCode.Newobj)) return null;
        var ctor = world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()));
        if (!IsDelegateCtor(ctor.Key, strict: true) || !Op(ILOpCode.Dup) || !Op(ILOpCode.Stsfld)
            || il.ReadInt32() != token || il.Offset != end) return null;
        reader = il;
        return new("delegate", 0, null, Del: new(self, fn.Def));
    }
}
