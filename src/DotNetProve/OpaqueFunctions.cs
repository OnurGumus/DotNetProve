sealed partial class Proof
{
    public HashSet<string> OpaqueAssumptions { get; } = [];
    readonly List<(MethodRef Method, Val Argument, Val Result, Cond Path)> _opaqueCalls = [];

    // The finite graph is an overapproximation: each edge has its own
    // solver model. A failure needs a fresh run from the seed where calls
    // along the entire history share the same congruence constraints.
    bool _replayOpaqueHistory;
    public Proof? OpaqueHistoryRetry() =>
        Refuted && _machine is { InductiveStep: null } && OpaqueAssumptions.Count != 0
            ? new Proof(world, nativeWidth)
            {
                AliasCase = AliasCase, RecursivePeers = RecursivePeers, _replayOpaqueHistory = true
            }
            : null;

    // Finite congruence over the applications in this proof. Equal contents
    // imply equal contents, without assuming reference identity or injectivity.
    Val OpaqueResult(MethodRef method, Val argument, State st)
    {
        if (_machine is { Reach: true })
            throw new Unsupported("[Reachable] requires concrete helpers in the goal and transition. [OpaqueDeterministic] is supported for [Prove] and [StateMachine].");
        if (_indices.Count != 0 || _mutation != null || _omitEnsures != null ||
            !(_code.HasAttribute(_self.H, "ProveAttribute") || _code.HasAttribute(_self.H, "StateMachineAttribute")))
            throw new Unsupported("[OpaqueDeterministic] requires an ordinary Boolean or workflow spec outside quantifiers");
        OpaqueAssumptions.Add(method.Key);
        var result = StringOf(_s.Fresh("opaque" + _opaqueCalls.Count, 32));
        foreach (var old in _opaqueCalls)
        {
            if (old.Method != method) continue;
            var both = _s.And(old.Path, st.Path);
            var same = _s.And(both, StringsEqual(old.Argument, argument, st.Mem, both));
            var equal = StringsEqual(old.Result, result, st.Mem, same);
            _s.Defs.Append($"(assert (=> {same.Smt} {equal.Smt}))\n");
        }
        _opaqueCalls.Add((method, argument, result, st.Path));
        return result;
    }
}
