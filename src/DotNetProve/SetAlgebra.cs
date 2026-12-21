sealed partial class Proof
{
    // At a named key, reuse the ordinary table lookup. All other keys
    // with the same membership in the input sets stay indistinguishable:
    // point updates only touch named keys, and algebra acts pointwise.
    // A mask names one such region, e.g. 011 is in A and B but not C.
    sealed class SetDomain
    {
        public readonly List<string> Inputs = [];
        public readonly Dictionary<(string Op, string Left, string Right), string> Results = new();

        // Each additional independent input doubles the number of
        // regions, regardless of how many elements the sets hold.
        public void CheckSize()
        {
            if (Inputs.Count > 10) throw new Unsupported("set algebra with more than ten input sets of one key type");
        }
    }

    readonly Dictionary<string, SetDomain> _setDomains = new();
    readonly Dictionary<string, Func<int, Cond>> _setRemainders = new();
    readonly Dictionary<(string, int), Cond> _regionMembership = new();

    SetDomain Sets(string key)
    {
        if (!_setDomains.TryGetValue(key, out var domain)) _setDomains[key] = domain = new();
        return domain;
    }

    void RegisterSetInput(string key, string version)
    {
        var domain = Sets(key);
        int index = domain.Inputs.Count;
        domain.Inputs.Add(version);
        if (domain.Results.Count != 0) domain.CheckSize();
        _setRemainders[version] = mask => (mask & (1 << index)) != 0 ? Cond.True : Cond.False;
    }

    Cond Remainder(string version, int mask)
    {
        if (!_setRemainders.TryGetValue(version, out var membership)) return Cond.False;
        if (!_regionMembership.TryGetValue((version, mask), out var present))
            _regionMembership[(version, mask)] = present = membership(mask);
        return present;
    }

    // Wait until every lookup and point update is known. Count each
    // distinct named key once, then add disjoint unobserved regions.
    // Small sums work well with the prover's bit-vector arithmetic.
    // For large partitions, integer sums avoid bit-blasting thousands
    // of adders. Both encodings cover the union of ten Int32-sized sets.
    void ConstrainSetSizes(SetDomain domain, Val[] keys, Cond[] distinct, int bits)
    {
        int regions = 1 << domain.Inputs.Count;
        bool wide = regions > 32;
        if (wide) _s.MixedTheory = true;
        string Number(ulong value) => wide ? value.ToString() : $"(_ bv{value} 64)";
        string Sum(IReadOnlyList<string> terms) => terms.Count switch
        {
            0 => Number(0),
            1 => terms[0],
            _ => $"({(wide ? "+" : "bvadd")} {string.Join(" ", terms)})"
        };
        string If(Cond present, string size) =>
            present.K == true ? size : $"(ite {present.Smt} {size} {Number(0)})";

        // Region zero (outside all inputs) cannot contribute to a result.
        // A region fits in any one of its input sets.
        string prefix = domain.Results.Values.First();
        var sizes = new string[regions];
        for (int mask = 1; mask < regions; mask++)
        {
            var name = $"region_{prefix}_{mask}";
            if (wide)
            {
                _s.Defs.Append($"(declare-const {name} Int)\n(assert (>= {name} 0))\n");
                sizes[mask] = name;
            }
            else sizes[mask] = _s.Resize(_s.Fresh(name, 31), 64, false).Smt;
        }
        if (bits < 64)
        {
            var occupied = distinct.Select(c => If(c, Number(1))).Concat(sizes.Skip(1)).ToArray();
            _s.Defs.Append($"(assert ({(wide ? "<=" : "bvule")} {Sum(occupied)} {Number(1UL << bits)}))\n");
        }

        foreach (string version in domain.Inputs.Concat(domain.Results.Values))
        {
            var terms = new List<string>();
            for (int i = 0; i < keys.Length; i++)
            {
                var member = ContainsEntry($"({version} {keys[i].Smt})");
                terms.Add(If(_s.And(distinct[i], member), Number(1)));
            }
            for (int mask = 1; mask < regions; mask++)
            {
                var member = Remainder(version, mask);
                if (member.K != false) terms.Add(If(member, sizes[mask]));
            }
            var count = TableCount(version);
            string size = wide ? $"(bv2int {count.Smt})" : _s.Resize(count, 64, false).Smt;
            _s.Defs.Append($"(assert (= {size} {Sum(terms)}))\n");
        }
    }

    string CombineSets(string key, string op, string a, string b)
    {
        var domain = Sets(key);
        if (domain.Results.TryGetValue((op, a, b), out var known)) return known;
        domain.CheckSize();
        string left = $"({a} k)", right = $"({b} k)";
        string present = $"(= ((_ extract 64 64) {right}) #b1)";
        string body = op switch
        {
            "Union" => $"(ite {present} {right} {left})",
            "Intersect" => $"(ite {present} {left} {Absent})",
            "Difference" => $"(ite {present} {Absent} {left})",
            "SymmetricDifference" => $"(ite {present} (ite (= ((_ extract 64 64) {left}) #b1) {Absent} {right}) {left})",
            _ => throw new Unsupported("set operation " + op)
        };
        string version = TableVersion(_s.Fresh("set_size" + _tableCounts.Count, 64), body);
        domain.Results.Add((op, a, b), version);
        _setRemainders[version] = mask =>
        {
            Cond x = Remainder(a, mask), y = Remainder(b, mask);
            return op switch
            {
                "Union" => _s.Or(x, y),
                "Intersect" => _s.And(x, y),
                "SymmetricDifference" => _s.Or(_s.And(x, _s.Not(y)), _s.And(y, _s.Not(x))),
                _ => _s.And(x, _s.Not(y))
            };
        };
        return version;
    }

    Cond SetRelation(string key, string op, string a, string b)
    {
        Cond Any(string operation, string x, string y) =>
            _s.NonZero(TableCount(CombineSets(key, operation, x, y)));
        if (op == "Overlaps") return Any("Intersect", a, b);
        if (op == "SetEquals") return _s.Not(Any("SymmetricDifference", a, b));
        if (op is "IsSuperset" or "IsSupersetOf" or "IsProperSuperset" or "IsProperSupersetOf") (a, b) = (b, a);
        Cond subset = _s.Not(Any("Difference", a, b));
        return op.StartsWith("IsProper", StringComparison.Ordinal) ? _s.And(subset, Any("Difference", b, a)) : subset;
    }

    // Snapshot the right operand before the receiver changes. A HashSet
    // subclass can supply its own IEnumerable<T> or ICollection<T>.Count.
    string HashSetSource(State st, Frame f, int pc, string key, Val source)
    {
        if (source.Table is { Region: >= 0 } table && table.HashSetKey == key)
        {
            if (!ExactCollection(st, table.Region))
                throw new Unsupported("HashSet algebra requires an exact HashSet<T> source to rule out custom enumeration");
            var version = st.Mem[table.Region];
            TableCount(version); // Reject a table invalidated by a call or loop.
            return version;
        }

        // Materialize short sequences as sets before applying the
        // operation. In particular, a repeated key only toggles once.
        ListV items;
        if (WholeArray(source) is int region && _regions[region].ArrayOf == ArrayElem(key)
            && SlotOf(key) is { Kind: 's' } slot)
        {
            Val length = ReadArrayLength(st, source, f, pc);
            Val stride = Smt.Const((ulong)source.Span!.ElemBytes, 64);
            items = new(length, i => ReadArrayItem(st.Mem,
                new(region, _s.Binary("bvmul", _s.Resize(i, 64, false), stride)), slot));
        }
        else if (source.Ref != null && SlotOf(key).Kind == 's')
            items = MutableListItems(st, source, key, "HashSet", f, pc);
        else throw new Unsupported("HashSet algebra on an unknown source");
        if (!ShortReduction(st, items.Length))
            throw new Unsupported($"HashSet array or list source needs a proven length of at most {ExactItems}");
        string result = TableVersion(ZeroIndex, Absent);
        for (ulong i = 0; i < ExactItems; i++)
        {
            Val index = Smt.Const(i, 32);
            Cond present = _s.Compare("bvult", index, items.Length);
            if (present.K == false || present.K == null && Answer(_s.And(st.Path, present), 150) == "unsat") break;
            Val k = TableKey(items.At(index), key, st);
            _observedKeys.TryAdd((key, k.Smt), k);
            var added = ChangeTable(result, k, ContainsEntry($"({result} {k.Smt})"), ZeroIndex);
            result = JoinTables(present, added, result);
        }
        return result;
    }

    void HashSetAlgebra(State st, Frame f, int pc, string key, string op, string a, Val other, Action<string, Cond> write)
    {
        NumericGuard(st, _s.Not(Smt.NullOf(other)), "passes null to a HashSet operation", f, pc);
        if (st.Path.K == false) return;
        string b = HashSetSource(st, f, pc, key, other);
        // Enumeration, resizing and temporary storage can allocate.
        if (f.NoAlloc) Allocates(st, "calls " + HashSetType + "::" + op, f, pc);
        if (op is "IsSubsetOf" or "IsSupersetOf" or "IsProperSubsetOf" or "IsProperSupersetOf" or "SetEquals" or "Overlaps")
        {
            st.Stack.Add(_s.FromCond(SetRelation(key, op, a, b)));
            return;
        }
        string operation = op switch
        {
            "UnionWith" => "Union",
            "IntersectWith" => "Intersect",
            "ExceptWith" => "Difference",
            "SymmetricExceptWith" => "SymmetricDifference",
            _ => throw new Unsupported("HashSet member " + op)
        };
        string next = CombineSets(key, operation, a, b);
        // The first three operations only add or only remove. XOR can
        // replace keys without changing the count, even for equal sizes.
        Cond changed = operation == "SymmetricDifference" ? _s.NonZero(TableCount(b)) :
            _s.Not(_s.Compare("=", TableCount(next), _s.Resize(TableCount(a), 64, false)));
        write(next, changed);
    }

    bool FSharpSetAlgebra(Callee call, string owner, string op, string[] types, string[] methods, State st, Frame f, int pc)
    {
        bool equality = op == "GenericEqualityIntrinsic" && methods is [var type] &&
            type.StartsWith(SetType + "<", StringComparison.Ordinal);
        if (!equality && owner is not (SetType or SetModule)) return false;
        if (!FSharpMember(call)) return false;
        if (!equality && op is not ("Union" or "op_Addition" or "Intersect" or "Difference" or "op_Subtraction"
            or "IsSubset" or "IsSuperset" or "IsProperSubset" or "IsProperSuperset"
            or "IsSubsetOf" or "IsSupersetOf" or "IsProperSubsetOf" or "IsProperSupersetOf")) return false;
        if (_indices.Count != 0) throw new Unsupported("a collection call inside a quantified predicate");
        var args = equality ? FunctionalTypes(methods[0]) : owner == SetModule ? methods : types;
        if (args.Length != 1 || call.Sig.ParameterTypes.Length != (call.HasThis ? 1 : 2))
            throw new Unsupported("set member " + call.Key);
        CheckTableTypes(args);
        // Comparisons can allocate traversal state in FSharp.Core too.
        if (f.NoAlloc) Allocates(st, "calls " + Short(call.Key), f, pc);

        Val right = PopNumber(st), left = PopNumber(st);
        Cond nilA = Smt.NullOf(left), nilB = Smt.NullOf(right);
        if (!equality)
        {
            NumericGuard(st, _s.Not(_s.Or(nilA, nilB)), "calls " + op + " on a null set", f, pc);
            if (st.Path.K == false) return true;
        }
        else if (left.IsNullLiteral || right.IsNullLiteral)
        {
            st.Stack.Add(_s.FromCond(_s.And(nilA, nilB)));
            return true;
        }
        if (left.Table is not { Region: -1, Version: var a } || right.Table is not { Region: -1, Version: var b })
            throw new Unsupported("set algebra on an unknown set");

        if (op is "Union" or "op_Addition" or "Intersect" or "Difference" or "op_Subtraction")
        {
            string operation = op switch { "op_Addition" => "Union", "op_Subtraction" => "Difference", _ => op };
            var version = CombineSets(args[0], operation, a, b);
            st.Stack.Add(MakeTable(version, false, ref st.Mem));
            return true;
        }

        Cond result = SetRelation(args[0], equality ? "SetEquals" : op, a, b);
        if (equality)
            result = _s.Or(_s.And(nilA, nilB), _s.And(_s.Not(_s.Or(nilA, nilB)), result));
        st.Stack.Add(_s.FromCond(result));
        return true;
    }
}
