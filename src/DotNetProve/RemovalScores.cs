sealed partial class Proof
{
    const string RemovedMinima = "Prove::SumOfRemovedMinima(Int32[],Int32,System.Func`3<Int32,Int32,Boolean>)Int64";
    sealed record RemovalResult(string Source, Val Length, Val Count, Val Left, Val Right, Val Sum, Cond Exit);
    // A tie can expose different next candidates only if there are
    // still two distinct entries between the opposing groups.
    int ShortArrayLimit => _removalTrial ? 4 : 3;
    bool _removalTrial;
    readonly List<RemovalResult> _removals = [];

    void RemovalMarker(State st, Frame f, int pc)
    {
        if (f.Method != _self || _indices.Count != 0 || PopNumber(st).Del is not { } eligible)
            throw new Unsupported("use SumOfRemovedMinima directly in a spec with a local predicate");
        RequireReadOnlyPredicate(eligible.Fn, "an eligibility predicate that changes memory");
        var count = PopNumber(st);
        var input = PopNumber(st);
        if (WholeArray(input) is not int id || _regions[id].ArrayOf != "UInt32")
            throw new Unsupported("selection needs a whole Int32 array");
        UseArray(st, id, f.Method, pc);
        var array = input.Span!;
        var length = array.Length;
        Cond Lt(Val x, Val y) => _s.Compare("bvult", x, y);
        Cond Eq(Val x, Val y) => _s.Compare("=", x, y);
        void Require(Cond c, string what)
        {
            Oblige(st, c, what, f.Method, pc);
            st.Path = _s.And(st.Path, c);
        }
        Require(_s.And(_s.Not(Smt.NullOf(input)), _s.Compare("bvule", count, length)), "invalid removal count or array");
        Cond Eligible(Val before, Val after, Cond path)
        {
            _mapping++;
            try
            {
                return PredicateResult(Run(eligible.Fn, DelegateArgs(eligible, before, after), [], path, st.Mem,
                    checks: f.ChecksAt(pc) | BodyChecks.NoThrow));
            }
            finally { _mapping--; }
        }
        if (count.K == 0 || st.Path.K == false)
        {
            st.Stack.Add(Smt.Const(0, 64));
            return;
        }

        // On small arrays compute the specification directly, independently
        // of queues. The bounded replay can only supply a counterexample.
        int size = length.K is <= 6 ? (int)length.K.Value :
            (_shortInputs || _removalTrial) && _inputArrays.Contains(id) ? ShortArrayLimit : -1;
        if (size >= 0)
        {
            var live = Enumerable.Range(0, size).Select(i => Lt(Smt.Const((uint)i, 32), length)).ToArray();
            var total = Smt.Const(0, 64);
            int rounds = size;
            if (_removalTrial && _twoStepTrial)
            {
                rounds = Math.Min(2, size);
                st.Path = _s.And(st.Path, _s.Compare("bvule", count, Smt.Const((uint)rounds, 32)));
            }
            for (int step = 0; step < rounds; ++step)
            {
                var active = Lt(Smt.Const((uint)step, 32), count);
                if (active.K == false) break;
                Val before = ZeroIndex, best = ZeroIndex, winner = PrefixPosition;
                var last = _s.Binary("bvsub", length, Smt.Const((uint)step + 1, 32));
                Cond found = Cond.False;
                for (int i = 0; i < size; i++)
                {
                    var index = Smt.Const((uint)i, 32);
                    var consider = _s.And(active, live[i]);
                    var after = _s.Binary("bvsub", last, before);
                    var path = _s.And(st.Path, consider);
                    var allowed = path.K == false ? Cond.False : _s.And(consider, Eligible(before, after, path));
                    var item = ElementOf(st, array, index);
                    // Strict improvement retains the first occurrence on a tie.
                    var take = _s.And(allowed, _s.Or(_s.Not(found), _s.Compare("bvslt", item, best)));
                    winner = _s.Ite(take, index, winner);
                    best = _s.Ite(take, item, best);
                    found = _s.Or(found, allowed);
                    before = _s.Binary("bvadd", before, _s.FromCond(live[i]));
                }
                Require(_s.Or(_s.Not(active), found), "no eligible position for removal");
                total = _s.Binary("bvadd", total, _s.Resize(best, 64, true));
                for (int i = 0; i < size; i++)
                    live[i] = _s.And(live[i], _s.Not(Eq(winner, Smt.Const((uint)i, 32))));
            }
            st.Stack.Add(total);
            return;
        }

        // Compare the predicate on every pair of possible ranks, not
        // merely those observed at the start or at the selected head.
        var scan = _removals.LastOrDefault(r => r.Source == MemoryVersion(st.Mem, id));
        if (scan == null) throw new Unsupported("no verified priority selection for this array");
        var l = ChoiceValue(32);
        var r = ChoiceValue(32);
        var valid = _s.And(Lt(l, length), Lt(r, _s.Binary("bvsub", length, l)));
        var domain = _s.And(st.Path, valid);
        var actual = Eligible(l, r, domain);
        var ends = _s.Or(Lt(l, scan.Left), Lt(r, scan.Right));
        var match = _s.And(scan.Exit, _s.And(Eq(length, scan.Length), Eq(count, scan.Count)));
        if (Answer(_s.And(st.Path, _s.Not(match)), limitMs: 1500) != "unsat" ||
            Answer(_s.And(domain, _s.Not(Eq(_s.FromCond(actual), _s.FromCond(ends)))), limitMs: 1500) != "unsat")
            throw new Unsupported("the selection count or eligible ranks do not match the verified scan");
        st.Stack.Add(scan.Sum);
    }
}
