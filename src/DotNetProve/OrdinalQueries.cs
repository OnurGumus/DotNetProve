using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string StringRow = ListInterface + "<String>";
    const string StringRows = ListPrefix + StringRow + ">";
    const string StringRowsInterface = ListInterface + "<" + StringRow + ">";
    const string OrderStrings = Linq + "Order(" + LinqSource + ",System.Collections.Generic.IComparer`1<!!0>)System.Linq.IOrderedEnumerable`1<!!0>`1";
    const string FilterStrings = Linq + "Where" + WithTest + LinqSource + "`1";
    const string TakeStrings = Linq + "Take(" + LinqSource + ",Int32)" + LinqSource + "`1";
    const string MaterializeStrings = Linq + "ToArray(" + LinqSource + ")!!0[]`1";
    const string SameStrings = Linq + "SequenceEqual(" + LinqSource + "," + LinqSource + ")Boolean`1";

    // Only original, read-only inputs have a stable ordering. In particular two
    // unknown arrays returned by calls need not represent the same snapshot.
    readonly HashSet<StringSequence> _inputStringArrays = new(ReferenceEqualityComparer.Instance);
    readonly Dictionary<StringSequence, Cond> _nullEntries = [];
    readonly Dictionary<string, OrdinalQuery> _ordinalQueries = [];
    readonly Dictionary<string, SliceRows> _sliceRows = [];
    sealed record OrdinalQuery(StringSequence Input, SpanV? Prefix = null, Val? Limit = null);
    sealed record SliceRows(Val Count, PrefixOrder? History = null, OrdinalSlice? Last = null);
    static readonly Val OrdinalComparer = new("ordinal", 0, null);

    // For a failed induction step rerun the real loops from entry with a
    // concrete sorted input. This mode can only confirm a counterexample.
    bool _ordinalTrial;
    static readonly string[] OrdinalSample = ["a", "aa", "ab", "b"];

    // Short execution can merge a zero-trip exit with a nonempty list.
    // Only the last row is observable on this retry, after checking its index.
    string JoinSampleRows(Cond c, SliceRows a, SliceRows b)
    {
        var count = _s.Ite(c, a.Count, b.Count);
        var last = a.Last ?? b.Last;
        if (a.Last is { } x && b.Last is { } y)
            last = new(x.Input, _s.Ite(c, x.Start, y.Start), _s.Ite(c, x.Count, y.Count));
        return SaveRows(new(count, Last: last));
    }

    OrdinalSlice SamplePrefix(State st, OrdinalQuery input, SpanV prefix)
    {
        st.Path = _s.And(st.Path, _s.Compare("=", prefix.Length, OneIndex));
        Val first = ElementOf(st, prefix, ZeroIndex);
        Val low = ZeroIndex, count = ZeroIndex;
        foreach (string value in OrdinalSample)
        {
            var c = Smt.Const(value[0], first.Width);
            low = _s.Binary("bvadd", low, _s.FromCond(_s.Compare("bvult", c, first)));
            count = _s.Binary("bvadd", count, _s.FromCond(_s.Compare("=", c, first)));
        }
        return CappedSlice(input.Input, low, _s.Binary("bvadd", low, count), input.Limit);
    }

    string SaveRows(SliceRows rows)
    {
        string name = "stringRows" + _sliceRows.Count;
        _sliceRows.Add(name, rows);
        return name;
    }

    bool NewOrdinalValue(Callee c, State st)
    {
        if (c.Key == "System.Collections.Generic.List`1::.ctor()Void" && c.TypeArgs is [StringRow])
        {
            RequireFrameworkMember(c);
            st.Stack.Add(MakeTable(SaveRows(new(ZeroIndex)), true, ref st.Mem, exact: true));
            return true;
        }
        if (c.Key == "System.Range::.ctor(System.Index,System.Index)Void" &&
            st.Stack[^1].Smt == "index" && st.Stack[^2].Smt == "index")
        {
            RequireFrameworkMember(c);
            var end = PopNumber(st).Items!.Peek();
            var start = PopNumber(st).Items!.Peek();
            st.Stack.Add(new("range", 0, null) { Items = ImmutableStack<Val>.Empty.Push(end).Push(start) });
            return true;
        }
        return false;
    }

    // Accept only the full body of x => x.StartsWith(captured, Ordinal).
    // An overload with culture-dependent comparison has no interval law.
    SpanV OrdinalPredicate(Val predicate)
    {
        if (predicate.Del is { Target.Clo: { } closure, Fn: var fn })
        {
            var md = fn.M.R.GetMethodDefinition(fn.H);
            if (md.RelativeVirtualAddress != 0 && !md.Attributes.HasFlag(System.Reflection.MethodAttributes.Static))
            {
                var body = fn.M.Pe.GetMethodBody(md.RelativeVirtualAddress);
                if (body.ExceptionRegions.Length == 0 &&
                    Instructions(new Frame { Method = fn, Il = body.GetILReader() }, false) is
                    [{ Argument: 1 }, { Argument: 0 }, { Code: Ldfld } field, { Code: Ldc_i4_4 },
                        { Code: Callvirt } call, { Code: Ret }] &&
                    world.Resolve(fn.M, MetadataTokens.EntityHandle(call.Operand)) is
                        { Key: "System.String::StartsWith(String,System.StringComparison)Boolean", HasThis: true } starts &&
                    closure.Fields.GetValueOrDefault(FieldName(fn.M, field.Operand)) is
                        { Null: null, Span: { ElemBytes: 2 } prefix })
                {
                    RequireFrameworkMember(starts);
                    return prefix;
                }
            }
        }
        throw new Unsupported("expected an ordinal StartsWith predicate over a captured non-null prefix");
    }

    bool OrdinalMember(Callee c, string[] types, string[] methods, State st, Frame f, int pc)
    {
        var stack = st.Stack;
        string key = c.Key;
        Val Pop() => PopNumber(st);
        void Guard(Cond ok, string why) => NumericGuard(st, ok, why, f, pc);
        if (_inputStringArrays.Count == 0 || _indices.Count != 0 || UsesZeroCore()) return false;
        if (key == "System.StringComparer::get_Ordinal()System.StringComparer" && !c.HasThis)
        {
            RequireFrameworkMember(c);
            stack.Add(OrdinalComparer);
            return true;
        }
        if (methods is ["String"] && c.ReferencedAssembly == "System.Linq" && !c.HasThis && DefinedBy(c, "System.Linq"))
        {
            if (f.NoAlloc) throw new Unsupported("allocation checks on ordered string queries");
            if (key is OrderStrings or Linq + "Contains(" + LinqSource + ",!!0)Boolean`1" &&
                stack[^2].Strings is { Length: { } length } input && _inputStringArrays.Contains(input) &&
                (key == OrderStrings ? ReferenceEquals(stack[^1], OrdinalComparer) : stack[^1].IsNullLiteral))
            {
                Pop();
                Guard(_s.Not(Smt.NullOf(Pop())), "enumerates a null array");
                if (_ordinalTrial)
                {
                    st.Path = _s.And(st.Path, _s.Compare("=", length, Smt.Const((ulong)OrdinalSample.Length, 32)));
                    _nullEntries[input] = Cond.False;
                }
                if (!_nullEntries.TryGetValue(input, out var any))
                {
                    var flag = _s.FreshBool("nullEntry" + _nullEntries.Count);
                    _inferredOrderState.Add(flag.Smt);
                    _nullEntries.Add(input, any = _s.And(_s.NonZero(length), flag));
                }
                if (key != OrderStrings) stack.Add(_s.FromCond(any));
                else
                {
                    if (Answer(_s.And(st.Path, any), limitMs: 500) != "unsat")
                        throw new Unsupported("ordering strings requires non-null entries");
                    Query(new(input));
                }
                return true;
            }
            if (key is FilterStrings or TakeStrings or MaterializeStrings &&
                stack[key == MaterializeStrings ? ^1 : ^2].Table is { } source &&
                _ordinalQueries.TryGetValue(source.Version, out var query))
            {
                var arg = key == MaterializeStrings ? null : Pop();
                Pop();
                if (key == FilterStrings && query.Prefix == null && query.Limit == null)
                    Query(query with { Prefix = OrdinalPredicate(arg!) });
                else if (key == TakeStrings && query.Limit == null && arg is { Width: 32 })
                    Query(query with { Limit = _s.Ite(_s.Compare("bvslt", arg, ZeroIndex), ZeroIndex, arg) });
                else if (key == MaterializeStrings)
                {
                    if (query.Prefix is { } prefix)
                    {
                        var order = new PrefixOrder(query.Input, prefix, query.Limit,
                            QueueIndexMap("prefixLo" + _prefixOrders.Count), QueueIndexMap("prefixHi" + _prefixOrders.Count));
                        _prefixOrders.Add(order);
                        Materialize(_ordinalTrial ? SamplePrefix(st, query, prefix) : PrefixSlice(order, prefix.Length));
                    }
                    else Materialize(CappedSlice(query.Input, ZeroIndex, query.Input.Length!, query.Limit));
                }
                else throw new Unsupported("a compound ordered string query");
                return true;
            }
            if (key == SameStrings && stack[^1].Strings?.Slice is { } a && stack[^2].Strings?.Slice is { } b)
            {
                Pop(); Pop();
                // Equal starts suffice. Distinct offsets may still contain duplicates.
                if (_ordinalTrial)
                {
                    // Every input uses the same sample of distinct values.
                    stack.Add(_s.FromCond(SameSlice(a, b with { Input = a.Input })));
                    return true;
                }
                var possible = _s.FreshBool("duplicateSlice" + _duplicateSlices++);
                _inferredOrderState.Add(possible.Smt);
                stack.Add(_s.FromCond(_s.And(_s.Compare("=", a.Count, b.Count), _s.Or(SameSlice(a, b), possible))));
                return true;
            }
        }
        if (key == "System.Index::op_Implicit(Int32)System.Index" && _ordinalQueries.Count != 0)
        {
            RequireFrameworkMember(c);
            var index = Pop();
            Guard(_s.Compare("bvsge", index, ZeroIndex), "constructs a negative index");
            stack.Add(new("index", 0, null) { Items = ImmutableStack<Val>.Empty.Push(index) });
            return true;
        }
        if (methods is ["String"] && !c.HasThis)
        {
            if (key == "System.Runtime.CompilerServices.RuntimeHelpers::GetSubArray(!!0[],System.Range)!!0[]`1" &&
                stack[^1] is { Smt: "range", Items: { } range } && stack[^2].Strings?.Slice is { } array)
            {
                RequireFrameworkMember(c);
                Pop(); Pop();
                Copy(array, range.Peek(), _s.Binary("bvsub", range.Pop().Peek(), range.Peek()));
                return true;
            }
            if (FSharpMember(c) && key == "Microsoft.FSharp.Collections.ArrayModule::GetSubArray(!!0[],Int32,Int32)!!0[]`1" &&
                stack[^3].Strings?.Slice is { } values)
            {
                var length = Pop();
                var start = Pop();
                Pop();
                Copy(values, start, length);
                return true;
            }
        }
        if (types is [StringRow] && c.HasThis && key is CollectionInterface + "::get_Count()Int32"
            or ListInterface + "::get_Item(Int32)!0" or "System.Collections.Generic.List`1::Add(!0)Void")
        {
            RequireFrameworkMember(c);
            Val? arg = c.Sig.ParameterTypes.Length == 0 ? null : Pop();
            if (Pop().Table is not { Region: >= 0 } list || !_sliceRows.TryGetValue(st.Mem[list.Region], out var rows))
                throw new Unsupported("an unknown list of string slices");
            if (arg == null) stack.Add(rows.Count);
            else if (arg.Strings?.Slice is { } slice)
            {
                Guard(_s.Compare("bvult", rows.Count, Smt.Const(MaxArrayLength, 32)), "overflows a row list");
                CheckWrite(st, list.Region, Smt.Const(0, 64), Smt.Const(1, 64), f.Method, pc, f.Caller);
                st.Mem = st.Mem.SetItem(list.Region, SaveRows(new(_s.Binary("bvadd", rows.Count, OneIndex), rows.History, slice)));
            }
            else if (_ordinalTrial && rows.Last is { } last && arg.Width == 32)
            {
                Guard(_s.Compare("bvult", arg, rows.Count), "reads a row out of range");
                st.Path = _s.And(st.Path, _s.Compare("=", arg, _s.Binary("bvsub", rows.Count, OneIndex)));
                PushSlice(last);
            }
            else if (rows is { History: { } order, Last: null } && arg.Width == 32)
            {
                Guard(_s.Compare("bvult", arg, rows.Count), "reads a row out of range");
                PushSlice(PrefixSlice(order, _s.Binary("bvadd", arg, OneIndex)));
            }
            else throw new Unsupported("an untracked string row");
            return true;
        }
        return false;

        void Query(OrdinalQuery q)
        {
            string name = "ordinalQuery" + _ordinalQueries.Count;
            _ordinalQueries.Add(name, q);
            stack.Add(MakeTable(name, false, ref st.Mem));
        }
        void PushSlice(OrdinalSlice slice) =>
            stack.Add(new("strings", 0, null) { Strings = new(-1, slice.Count, slice) });
        void Materialize(OrdinalSlice slice)
        {
            if (f.NoAlloc) throw new Unsupported("allocation checks on ordered string slices");
            PushSlice(slice);
        }
        void Copy(OrdinalSlice source, Val start, Val count)
        {
            Guard(_s.And(_s.Compare("bvule", start, source.Count),
                _s.Compare("bvule", count, _s.Binary("bvsub", source.Count, start))), "copies a string slice out of range");
            Materialize(new(source.Input, _s.Binary("bvadd", source.Start, start), count));
        }
    }

    int _duplicateSlices;
}
