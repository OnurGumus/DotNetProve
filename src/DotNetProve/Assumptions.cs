// An Assume that a proof took on trust, at its call. A precondition counts
// too when nobody can tell whether the spec states it or F# copied it.
sealed record TrustedAssume(MethodRef Method, int Pc, string Message, ClauseOrigin Origin = ClauseOrigin.Written, string Clause = "Assume")
{
    public bool Accepted { get; init; }
    public string? RuntimeKind { get; init; }
    public string Place => $"{Method.Key[..Method.Key.IndexOf('(')]} IL_{Pc:x4}" + Origin switch
    {
        ClauseOrigin.Inlined => " inlined from a helper",
        ClauseOrigin.Unknown => " possibly inlined from a helper",
        _ => ""
    };

    public static string InvalidWitness(MethodRef method, IEnumerable<TrustedAssume> sites) =>
        $"skipped: [AssumeContract] {method.Key[..method.Key.IndexOf('(')]} must hold without {Describe(sites)}";

    public static string Describe(IEnumerable<TrustedAssume> sites) => string.Join(", ", sites
        .GroupBy(a => a.Clause).OrderBy(g => g.Key, StringComparer.Ordinal)
        .Select(g => $"the {g.Key} in " + string.Join(", ", g.Select(a => a.Place).Order(StringComparer.Ordinal))));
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
            $"contradictory assumption: no execution reaching the {a.Clause} in {a.Method.Key[..a.Method.Key.IndexOf('(')]} satisfies it", a.Method));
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
            if (origin != ClauseOrigin.Written) site = site with { Origin = origin };
            else if (f.Pass == null || owed) return;
            // After the block, a caller relying on Ensures never sees it.
            else if (_statesDomain) _hiddenAssumes.Add(site);
        }
        Trust(site, st, c);
    }

    void Trust(TrustedAssume site, State st, Cond c)
    {
        var (broken, kept) = _assumes.GetValueOrDefault(site, (Cond.False, Cond.False));
        _assumes[site] = (_s.Or(broken, _s.And(st.Path, _s.Not(c))), _s.Or(kept, _s.And(st.Path, c)));
    }

    // A copied precondition would narrow a claim whose source never says so.
    void TrustRequires(State st, Cond c, Frame f, string message, int pc)
    {
        if (!f.Root || _secondCall || st.Path.K == false || c.K == true || OriginOf(f.Method, pc) != ClauseOrigin.Unknown) return;
        string clause = Clauses(f.Method).First(x => x.Pc == pc).Clause;
        Trust(new(f.Method, pc, message, ClauseOrigin.Unknown, clause), st, c);
    }

    // The EndContractBlock that makes an if-throw a precondition.
    (int Pc, ClauseOrigin Origin)? GuardEnd(MethodRef method, int pc)
    {
        foreach (var (clause, at, _) in Clauses(method))
            if (clause == "EndContractBlock" && at > pc) return (at, OriginOf(method, at));
        return null;
    }

    // An if-throw in the contract block has no condition of its own here.
    // Some other path always continues past it.
    void TrustGuard(State st, Frame f)
    {
        if (!f.Root || _secondCall || st.Path.K == false || !f.Method.M.IsFSharp || f.Method.M.WritesThrow(f.Method.H, st.Pc)) return;
        var site = GuardEnd(f.Method, st.Pc) is (var end, ClauseOrigin.Unknown)
            ? new TrustedAssume(f.Method, end, "", ClauseOrigin.Unknown, "EndContractBlock")
            : new TrustedAssume(f.Method, st.Pc, "", ClauseOrigin.Unknown, "throw");
        _assumes[site] = (_s.Or(_assumes.GetValueOrDefault(site, (Cond.False, Cond.True)).Item1, st.Path), Cond.True);
    }

    // Unlike an input restriction, a runtime contract can also supply the
    // behavior observed in a counterexample. Record only reachable calls.
    void RuntimeContract(Frame f, State st, int pc, string kind, string clause, string message, bool accepted = false)
    {
        var site = new TrustedAssume(f.Method, pc, message, Clause: clause) { RuntimeKind = kind, Accepted = accepted };
        var path = _s.Or(_assumes.GetValueOrDefault(site, (Cond.False, Cond.False)).Item1, st.Path);
        _assumes[site] = (path, path);
    }

    // For ordinary assumptions, ask only after a proof. A path already includes the assumptions
    // before it, so one implied by an earlier trusted assumption adds nothing.
    public void CollectAssumes(TrustedAssumes trusted, bool runtimeOnly = false)
    {
        if (!runtimeOnly)
            foreach (var site in _receiverAssumptions) trusted.Include(site, possible: true);
        if (_assumes.Count == 0) return;
        string hints = _s.QuantifierHints();
        // An unsat answer about the abstract predicates carries over to the
        // real ones. Any other answer needs the real quantifiers.
        string? check = SimplifyTextResults ? ProductQuery.Check : null;
        var sites = _assumes.Where(p => !runtimeOnly || p.Key.RuntimeKind != null).ToArray();
        // Only an unsatisfiable union discharges every site. Cap this
        // optional probe so reachable assumptions still get their own checks.
        var paths = sites.Select(p => p.Value.Broken).Where(c => c.K != false).Distinct().ToArray();
        if (paths.Length > 1 && paths.All(c => c.K == null) &&
            JointlyImpossible(paths.Select(c => c.Smt), 3000, hints, check: check))
            return;
        string? quantified = _s.Quantifiers.Count == 0 ? null : QuantifiedDefinitions(_s.Defs.ToString());
        bool Impossible(Cond path)
        {
            // For prefix tables, try the same small model as the entry check
            // before instantiating every predicate at every read. Only sat
            // with the actual quantifiers transfers from the sample.
            if (_samplePrefixTable != null && quantified != null &&
                Answer(path, QueryPlan.CoverageBudget(AssumeLimitMs, quantified: true, sampled: false),
                    SampleArrayLengths(true), quantified, PrefixCheck) == "sat")
                return false;
            return Answer(path, AssumeLimitMs, hints, check: check) == "unsat" ||
                quantified != null && Answer(path, AssumeLimitMs, hints, quantified, check) == "unsat";
        }
        foreach (var (site, (broken, kept)) in sites)
        {
            if (Impossible(broken)) continue;
            if (_hiddenAssumes.Contains(site)) trusted.Hidden.Add(site);
            // A runtime contract has no condition of its own, so both are the
            // question just answered.
            else trusted.Include(site, kept.Smt == broken.Smt || !Impossible(kept));
        }
    }

    const int AssumeLimitMs = 10000;
}
