sealed partial class Proof
{
    // Installed only on the main Boolean check. The runner uses the same
    // module, alias case, width and solver, with a fresh symbolic heap.
    // Direct unrolling has stricter input requirements than replaying
    // verified loop prefixes, which also supports masks and write frames.
    bool _canUnrollArrays;
    public Func<Proof, string>? ShortInputRun { private get; set; }
    bool _shortInputs, _groupRetry;
    bool ExactFailure(string? what) =>
        what is "returns false" or RepeatedScan || _groupRetry && what == "divides by zero";
    const string RepeatedScan = "repeats a loop state without progress";

    // Only observe exact execution from the spec entry. ReadOnlyScan
    // excludes other back edges, calls, argument stores and heap writes.
    // Its write set covers every local that can change between visits.
    Loop? WatchedScan(Frame f, Val[] args)
    {
        if (!ProofRules.LoopContext(0, _quiet, _constructing, _indices.Count, !_cctorOf.IsNil) ||
            ScanInstructions(f, args) is not { } code || ReadOnlyScan(code) is not { } scan ||
            !WritesOnlyInt32Locals(f, scan.Loop)) return null;
        return scan.Loop;
    }

    // Both visits have taken the guard. A reachable return to the same
    // instruction with identical state can repeat indefinitely. Continue
    // exploring the inputs on which some part of the state changed.
    State? ObserveScan(Frame f, Loop scan, List<State> states, State? previous)
    {
        if (states is not [{ Stack.Count: 0 } current]) return null;
        if (previous != null && previous.Mem == current.Mem)
        {
            Cond same = previous.Path;
            foreach (var (_, slot) in scan.Modified)
            {
                Val a = previous.Locals[slot], b = current.Locals[slot];
                if (a.Width != 32 || b.Width != 32) return null;
                same = _s.And(same, _s.Compare("=", a, b));
            }
            Cond changed = _s.Not(same);
            Oblige(current, changed, RepeatedScan, f.Method, scan.Header);
            current.Path = _s.And(current.Path, changed);
        }
        return current.Fork(current.Pc, current.Path);
    }

    public sealed class ShortInputWitness(Proof proof, string result) : Exception
    {
        public Proof Proof => proof;
        public string Result => result;
    }

    // Try once on small inputs when a scan or grouping summary is
    // inconclusive. A miss makes no new assumptions in the main proof.
    void SearchShortInputs()
    {
        if (!_canUnrollArrays || ShortInputRun is not { } run || (_inputArrays.Count == 0 && _groupSymbols.Count == 0) || Bound != null ||
            _quiet != 0 || _constructing != 0 || _indices.Count != 0) return;
        ShortInputRun = null;
        var candidate = new Proof(world, nativeWidth)
        {
            AliasCase = AliasCase, RecursivePeers = RecursivePeers, _shortInputs = true, _groupRetry = _groupSymbols.Count != 0
        };
        var parent = _solver.Budget;
        using var budget = CancellationTokenSource.CreateLinkedTokenSource(parent);
        budget.CancelAfter(_groupSymbols.Count == 0 ? 1000 : 4000);
        try
        {
            _solver.Budget = budget.Token;
            string result = run(candidate);
            // No proof, failed induction step, exhausted model or partial
            // answer can replace the ordinary run. A group-dependent
            // division failure must also reproduce on the exact input.
            if (candidate.Refuted && candidate.Found.Count != 0 &&
                candidate.Found.All(f => f is { Answer: "sat", UnderInvariant: false } && candidate.ExactFailure(f.Failure)))
                throw new ShortInputWitness(candidate, result);
        }
        catch (Exception e) when (e is Unsupported or PossibleEscape) { }
        catch (OperationCanceledException) when (!parent.IsCancellationRequested && budget.IsCancellationRequested) { }
        finally { _solver.Budget = parent; }
    }
}
