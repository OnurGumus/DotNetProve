sealed partial class Proof
{
    const string MaxSubsets = "Prove::MaxOverSubsets(Int32,Int32,System.Func`2<Prove/Subset,Int64>)Int64";
    const string SumSubset = "Prove::Sum(Int32[],Prove/Subset)Int64";
    const string MinSubset = "Prove::Min(Int32[],Prove/Subset)Int32";

    // The prefix witness suggests a feasible set. Even an unrelated
    // scan can only suggest a candidate, never dictate the maximum.
    sealed record PrefixChoice(RowOrder Rows, SpanV Values, SpanV Keys, State Entry, Val Position);
    PrefixChoice? _prefixChoice;
    readonly HashSet<string> _scoreHistory = [];
    readonly HashSet<string> _choiceRanks = [];
    int _subsetValues;
    Val ChoiceValue(int bits)
    {
        var value = _s.Fresh($"choice{_subsetValues++}", bits);
        _inferredOrderState.Add(value.Smt);
        return value;
    }

    sealed record Subset(Val Length, Val Count, PrefixChoice? Order, Val Last, bool Top, int Mask = 0) : ScoreExpression
    {
        public Val? PrefixSum, BoundaryKey;
        public string? TopSource;
    }

    void SubsetMarker(string key, State st, Frame f, int pc)
    {
        Val Pop() { var value = st.Stack[^1]; st.Stack.RemoveAt(st.Stack.Count - 1); return value; }
        void Require(Cond fact, string message)
        {
            Oblige(st, fact, message, f.Method, pc);
            st.Path = _s.And(st.Path, fact);
        }
        Val Aggregate(Val input, Subset choice, bool minimum)
        {
            if (WholeArray(input) is not int id || _regions[id].ArrayOf != "UInt32")
                throw new Unsupported("a subset score needs a complete Int32 array");
            UseArray(st, id, f.Method, pc);
            Require(_s.And(_s.Not(Smt.NullOf(input)), _s.Compare("=", input.Span!.Length, choice.Length)),
                "subset score array length differs from the choice range");
            return SubsetAggregate(st, choice, input.Span!, minimum);
        }
        if (key != MaxSubsets)
        {
            if (Pop().Scores is not Subset choice)
                throw new Unsupported("a subset aggregate outside its score");
            st.Stack.Add(Aggregate(Pop(), choice, key == MinSubset));
            return;
        }
        if (f.Method != _self || _indices.Count != 0 || Pop().Del is not { } score)
            throw new Unsupported("use MaxOverSubsets directly in a spec with a local scoring function");
        // F# can compile (fun s -> Prove.Sum(values, s)) as a
        // delegate bound directly to the marker's first argument.
        bool directSum = score.Fn.M.IsFSharp && score.Fn.Key == "Prove::Sum(Int32[],ProveSubset)Int64"
            && score.Target?.Span != null;
        if (!directSum) RequireReadOnlyPredicate(score.Fn, "a subset score that changes memory");
        _firstChoice = Math.Min(_firstChoice, _obligations.Count);
        var count = Pop();
        var length = Pop();
        Require(_s.And(_s.Compare("bvsgt", count, ZeroIndex), _s.Compare("bvsle", count, length)),
            "subset size must be positive and fit the range");

        if (st.Path.K == false)
        {
            st.Stack.Add(Smt.Const(0, 64));
            return;
        }

        Val Evaluate(Subset choice)
        {
            if (directSum) return Aggregate(score.Target!, choice, false);
            var arg = new Val("scores", 0, null) { Scores = choice };
            List<Return> returns;
            _mapping++;
            try
            {
                returns = Run(score.Fn, DelegateArgs(score, arg), [], st.Path, st.Mem,
                    checks: f.ChecksAt(pc) | BodyChecks.NoThrow);
            }
            finally { _mapping--; }
            if (returns is not [{ Value: { Width: 64 } value } result])
                throw new Unsupported("a subset score without a single Int64 result");
            if (choice.PrefixSum is { } sum && choice.BoundaryKey is { } factor)
            {
                var x = _s.Resize(factor, 64, true);
                var product = _s.Binary("bvmul", sum, x);
                var exact = _s.Binary("bvmul", _s.Resize(sum, 128, true), _s.Resize(x, 128, true));
                _s.TrackSignedProduct(sum, x, product, _s.Compare("=", _s.Resize(product, 128, true), exact));
            }
            st.Path = result.Path;
            return value;
        }
        if (length.K == 1 || _singletonTrial && Answer(_s.And(st.Path, _s.Not(_s.Compare("=", length, OneIndex)))) == "unsat")
        {
            st.Stack.Add(Evaluate(new(length, count, null, ZeroIndex, false, 1)));
            return;
        }
        // An independent finite oracle for small examples. Distinct
        // positions still yield different choices when values tie.
        if (length.K is > 0 and <= 5 && count.K is > 0 && count.K <= length.K)
        {
            var masks = Enumerable.Range(1, (1 << (int)length.K.Value) - 1)
                .Where(mask => System.Numerics.BitOperations.PopCount((uint)mask) == (int)count.K.Value);
            st.Stack.Add(new ScoreOrder(_s, false).Reduce(masks.Select(mask =>
                Evaluate(new(length, count, null, ZeroIndex, false, mask)))));
            return;
        }
        RequireExactWitness("subset scores");
        var order = _prefixChoice;
        if (order != null && order.Rows.Length.Smt != length.Smt &&
            Answer(_s.And(st.Path, _s.Not(_s.Compare("=", length, order.Rows.Length))), limitMs: 500) != "unsat")
            order = null;
        Cond Fits(Val j) => _s.And(_s.Compare("bvule", _s.Binary("bvsub", count, OneIndex), j),
            _s.Compare("bvult", j, length));
        var last = ChoiceValue(32);
        _s.NoteAccess(last.Smt);
        _choiceRanks.Add(last.Smt);
        st.Path = _s.And(st.Path, Fits(last));
        // Evaluate an arbitrary choice first. In particular all checks on
        // the callback must hold even on choices that don't maximize it.
        var maximum = Evaluate(new(length, count, order, last, false));
        // A maximizer exists in this finite, nonempty domain. Its
        // score dominates that of every concrete feasible choice.
        var end = _s.Binary("bvsub", length, OneIndex);
        if (order != null) end = _s.Ite(Fits(order.Position), order.Position, end);
        _choiceRanks.Add(end.Smt);
        var candidate = Evaluate(new(length, count, order, end, true));
        st.Path = _s.And(st.Path, _s.Compare("bvsge", maximum, candidate));
        st.Stack.Add(maximum);
    }

    Val SubsetAggregate(State st, Subset set, SpanV array, bool minimum)
    {
        Val Wide(Val x) => _s.Resize(x, 64, true);
        if (set.Mask != 0)
        {
            var items = Enumerable.Range(0, 5).Where(i => (set.Mask & (1 << i)) != 0)
                .Select(i => ElementOf(st, array, Smt.Const((uint)i, 32)));
            return minimum ? new ScoreOrder(_s, true).Reduce(items)
                : items.Select(Wide).Aggregate((a, b) => _s.Binary("bvadd", a, b));
        }
        void Fact(Cond fact) => st.Path = _s.And(st.Path, fact);
        Val Item()
        {
            var i = ChoiceValue(32);
            _s.NoteAccess(i.Smt);
            _choiceReads.Add(i.Smt);
            Fact(_s.Compare("bvult", i, set.Length));
            return ElementOf(st, array, i);
        }
        Val? bound = null;
        if (set.Order is { } order)
        {
            string memory = MemoryVersion(st.Mem, array.Mem);
            if (minimum && order.Rows.Keys == memory)
            {
                // Descending keys make the last chosen position a minimum.
                ObserveRow(order.Entry, order.Keys, set.Last);
                var key = ElementOf(order.Entry, order.Keys, set.Last);
                set.BoundaryKey = key;
                if (!set.Top) return key;
                // A choice from this prefix might omit the last position.
                var min = Item();
                Fact(_s.Compare("bvsle", key, min));
                return min;
            }
            if (!minimum && order.Rows.Items == memory)
            {
                // All selected rows lie in this prefix. Its top k entries
                // attain the largest sum among all such k-element choices.
                bound = set.PrefixSum = LargestSum(order.Entry, order.Values, _s.Binary("bvadd", set.Last, OneIndex), set.Count);
            }
        }
        if (minimum) return Item();
        if (set.Order == null)
        {
            // The top entries in one column are a valid choice. Different
            // columns need not attain their respective maxima together.
            string source = MemoryVersion(st.Mem, array.Mem);
            if (!set.Top || (set.TopSource ??= source) == source)
                bound = LargestSum(st, array, set.Length, set.Count);
        }
        var sum = set.Top && bound != null ? bound : ChoiceValue(64);
        if (!set.Top && bound != null) Fact(_s.Compare("bvsle", sum, bound));
        Val TimesCount(Val value)
        {
            var n = Wide(set.Count);
            var x = Wide(value);
            var product = _s.Binary("bvmul", n, x);
            _s.TrackSignedProduct(n, x, product, Cond.True);
            return product;
        }
        Fact(_s.Compare("bvsle", TimesCount(Item()), sum));
        Fact(_s.Compare("bvsle", sum, TimesCount(Item())));
        return sum;
    }
}
