// An Assume that a proof took on trust, at its call.
sealed record TrustedAssume(MethodRef Method, int Pc, string Message, AssumeOrigin Origin = AssumeOrigin.Written)
{
    public string Place => $"{Method.Key[..Method.Key.IndexOf('(')]} IL_{Pc:x4}" + Origin switch
    {
        AssumeOrigin.Inlined => " inlined from a helper",
        AssumeOrigin.Unknown => " possibly inlined from a helper, source not found",
        _ => ""
    };
}

// The trusted assumptions behind one result, over all its input arrangements.
sealed class TrustedAssumes
{
    // Whether some execution can satisfy the condition where it is assumed.
    readonly Dictionary<TrustedAssume, bool> _own = new();

    public HashSet<TrustedAssume> Own => _own.Keys.ToHashSet();
    // Restrictions the method's callers never see. They leave its own claim
    // alone (a spec's stated domain), but not a proof relying on its contract.
    public HashSet<TrustedAssume> Hidden { get; } = [];

    public void Include(TrustedAssume site, bool possible) =>
        _own[site] = _own.GetValueOrDefault(site) || possible;

    public IEnumerable<ProofDiagnostic> Diagnostics() => _own.Where(a => !a.Value).Select(a => a.Key)
        .OrderBy(a => a.Place, StringComparer.Ordinal)
        .Select(a => new ProofDiagnostic("PROVE011", a.Pc,
            $"contradictory assumption: no execution reaching the Assume in {a.Method.Key[..a.Method.Key.IndexOf('(')]} satisfies it", a.Method));
}

sealed partial class Proof
{
    readonly Dictionary<TrustedAssume, (Cond Broken, Cond Kept)> _assumes = new();
    readonly HashSet<TrustedAssume> _hiddenAssumes = [];
    bool _statesDomain;

    // Assume has no runtime check. In a Boolean spec's own body, or on entry
    // to another checked method, it states what the claim covers. Anywhere
    // else it hides an execution from the reader of that claim.
    void TrustAssume(State st, Cond c, Frame f, string message)
    {
        if (st.Path.K == false || c.K == true) return;
        // A call site owes the condition as an obligation of its own.
        if (f.Pass?.CallSite != null) return;
        // The first call already covers every snapshot of the statics.
        if (_secondCall) return;
        var site = new TrustedAssume(f.Method, st.Pc, message);
        if (f.Root && (_statesDomain || st.Pc < f.PreconditionsEnd))
        {
            // Without a contract, callers run the body and meet the Assume
            // there. Inside the contract block they must establish it.
            bool owed = f.Pass != null && st.Pc < Contracts(f.Method).BlockEnd;
            if (owed && !_statesDomain) return;
            // A copy of a helper's Assume is not part of the spec as written.
            var origin = OriginOf(f.Method, st.Pc);
            if (origin != AssumeOrigin.Written) site = site with { Origin = origin };
            else if (f.Pass == null || owed) return;
            // After the block, a caller relying on Ensures never sees it.
            else if (_statesDomain) _hiddenAssumes.Add(site);
        }
        var (broken, kept) = _assumes.GetValueOrDefault(site, (Cond.False, Cond.False));
        _assumes[site] = (_s.Or(broken, _s.And(st.Path, _s.Not(c))), _s.Or(kept, _s.And(st.Path, c)));
    }

    // Ask only after a proof. A path already includes the assumptions before
    // it, so one implied by an earlier trusted assumption adds nothing.
    public void CollectAssumes(TrustedAssumes trusted)
    {
        if (_assumes.Count == 0) return;
        string hints = _s.QuantifierHints();
        string? quantified = _s.Quantifiers.Count == 0 ? null : QuantifiedDefinitions(_s.Defs.ToString());
        // An unsat answer about the abstract predicates carries over to the
        // real ones. Any other answer needs the real quantifiers.
        bool Impossible(Cond path) => Answer(path, AssumeLimitMs, hints) == "unsat" ||
            quantified != null && Answer(path, AssumeLimitMs, hints, quantified) == "unsat";
        foreach (var (site, (broken, kept)) in _assumes)
        {
            if (Impossible(broken)) continue;
            if (_hiddenAssumes.Contains(site)) trusted.Hidden.Add(site);
            else trusted.Include(site, !Impossible(kept));
        }
    }

    const int AssumeLimitMs = 10000;
}
