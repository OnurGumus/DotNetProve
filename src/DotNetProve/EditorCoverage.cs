using System.Reflection.Metadata;
using System.Text;

sealed record AsyncCoverage(MethodDefinitionHandle Source, (int Start, int End)[] Hidden, HashSet<int> AwaiterTests);

// Index visible sequence point starts once per requested assembly. A lookup for a
// diagnostic can fall back to a nearby point. Coverage needs an exact offset.
sealed partial class Module
{
    public Dictionary<MethodDefinitionHandle, Dictionary<int, int>> EditorPoints(List<SourceSpan> points, Proof probe,
        Dictionary<MethodDefinitionHandle, AsyncCoverage> asyncBodies)
    {
        Dictionary<MethodDefinitionHandle, Dictionary<int, int>> index = [];
        if (PortablePdb() is not { } pdb || R.IsAssembly && Excluded(R.GetAssemblyDefinition().GetCustomAttributes())) return index;
        try
        {
            var kickoffs = probe.CoverageKickoffs(this, pdb);
            var excluded = CoverageExclusions(probe, kickoffs);
            var markers = pdb.Documents.Where(d => MarkerHashes.Contains(
                Convert.ToHexString(pdb.GetBlobBytes(pdb.GetDocument(d).Hash)))).ToHashSet();
            var legacy = pdb.Documents.Where(d => !markers.Contains(d) && LegacyMarkers(pdb, d)).ToHashSet();
            foreach (var method in R.MethodDefinitions)
            {
                var info = pdb.GetMethodDebugInformation(method.ToDebugInformationHandle());
                var kickoff = kickoffs.GetValueOrDefault(method);
                if (excluded.Contains(method) || excluded.Contains(kickoff)) continue;
                if (!kickoff.IsNil && (IsFSharp || HasAttribute(kickoff, "AsyncStateMachineAttribute")))
                {
                    // The compiler hides resume dispatch and awaiter tests.
                    // Preserve visible decisions in the same MoveNext body.
                    List<(int, int)> hidden = [];
                    int? start = null;
                    foreach (var p in info.GetSequencePoints())
                    {
                        if (p.IsHidden) start ??= p.Offset;
                        else if (start is int first)
                        {
                            hidden.Add((first, p.Offset));
                            start = null;
                        }
                    }
                    if (start.HasValue) hidden.Add((start.Value, int.MaxValue));
                    asyncBodies[method] = new(kickoff, hidden.ToArray(), IsFSharp ? probe.AwaiterTests(this, method) : []);
                }
                foreach (var p in info.GetSequencePoints())
                {
                    if (p.IsHidden || p.Document.IsNil || p.StartLine < 1 || markers.Contains(p.Document)) continue;
                    if (legacy.Contains(p.Document) && MarkerType(method)) continue;
                    if (!index.TryGetValue(method, out var offsets)) index[method] = offsets = [];
                    offsets[p.Offset] = points.Count;
                    points.Add(new(SourcePath(pdb, p.Document), p.StartLine, p.StartColumn, p.EndLine, p.EndColumn));
                }
            }
        }
        catch (BadImageFormatException)
        {
            points.Clear();
            index.Clear();
        }
        return index;
    }
}

sealed partial class Proof
{
    public Dictionary<MethodDefinitionHandle, MethodDefinitionHandle> CoverageKickoffs(Module m, MetadataReader pdb)
    {
        Dictionary<MethodDefinitionHandle, MethodDefinitionHandle> owners = [];
        foreach (var h in m.R.MethodDefinitions)
        {
            var source = pdb.GetMethodDebugInformation(h.ToDebugInformationHandle()).GetStateMachineKickoffMethod();
            if (!source.IsNil) owners[h] = source;
        }
        // F# can omit the portable PDB state-machine record. Recover
        // the owner from the type argument of the builder's Start call.
        if (m.IsFSharp && m.R.MethodDefinitions.Any(h => m.R.StringComparer.Equals(m.R.GetMethodDefinition(h).Name, "MoveNext")))
        {
            var machines = new Dictionary<TypeDefinitionHandle, MethodRef>();
            var methods = m.R.MethodDefinitions.Select(h => world.Resolve(m, h).RequireDefinition()).ToArray();
            foreach (var _ in CallerSites(methods, machines)) { }
            foreach (var method in methods)
                if (TaskKickoff(method, machines) is { } source) owners.TryAdd(method.H, source.H);
        }
        return owners;
    }

    // F# maps the awaiter's fast-path test to the same line as do!/let!.
    public HashSet<int> AwaiterTests(Module m, MethodDefinitionHandle method)
    {
        var body = m.Pe.GetMethodBody(m.R.GetMethodDefinition(method).RelativeVirtualAddress);
        return Calls(m, body.GetILReader()).Where(c => c.Target != null && Short(c.Target.Key) is
            YieldAwaiter + "::get_IsCompleted" or TaskAwaiter + "::get_IsCompleted" or TaskAwaiter + "`1::get_IsCompleted"
            or ValueTaskAwaiter + "`1::get_IsCompleted").Select(c => c.End).ToHashSet();
    }

    public CoverageIndex? EditorPoints;
    // Ownership checks analyze transfers across the control-flow graph.
    // These points carry no claim about the feasibility of a runtime path.
    public HashSet<int>? ScopePoints { get; private set; }

    // Bound the cost of optional evidence on large methods and unrolled loops.
    const int MaxEditorPaths = 64;
    Dictionary<string, HashSet<int>>? _pointPaths;

    void VisitPoint(Frame frame, int pc, Cond path)
    {
        if (pc < frame.PreconditionsEnd || frame.Points == null || !frame.Points.TryGetValue(pc, out int id)) return;
        VisitEvidence(id, path);
    }

    void VisitEdge(Frame frame, int pc, int target, Cond path)
    {
        if (frame.Points != null && pc >= frame.PreconditionsEnd &&
            EditorPoints!.Edge(frame.Method.H, pc, target, out int id))
            VisitEvidence(id, path);
    }

    void VisitEvidence(int id, Cond path)
    {
        // Coverage follows the proof's symbolic paths, including induction
        // states allowed by a loop invariant. It does not imply runtime reachability.
        if (path.K == false) return;
        PointsOnPath(path.Smt)?.Add(id);
    }

    HashSet<int>? PointsOnPath(string path)
    {
        _pointPaths ??= [];
        if (!_pointPaths.TryGetValue(path, out var points))
        {
            if (_pointPaths.Count >= MaxEditorPaths) return null;
            _pointPaths[path] = points = [];
        }
        return points;
    }

    void PublishPredicatePoints(Dictionary<string, HashSet<int>> paths, Cond caller, string prior)
    {
        foreach (var (path, ids) in paths)
            PointsOnPath($"(and {caller.Smt} {prior} {path})")?.UnionWith(ids);
    }

    // An induction head starts unconstrained. Hold its annotation
    // visits separately until all the invariants have been assumed.
    // Compose only the optional coverage query, leaving proof terms alone.
    sealed class InvariantVisits : IDisposable
    {
        readonly Proof _proof;
        Dictionary<string, HashSet<int>>? _outer;

        public InvariantVisits(Proof proof)
        {
            _proof = proof;
            _outer = proof._pointPaths;
            proof._pointPaths = null;
        }

        public void Dispose() => _proof._pointPaths = _outer;

        // A synchronous annotation can have several exits. Resume the
        // ordinary traversal for each, then continue collecting annotations.
        public void Finish(Cond holds, Action? resume = null)
        {
            var visits = _proof._pointPaths;
            _proof._pointPaths = _outer;
            if (visits != null && holds.K != false)
                foreach (var (path, ids) in visits)
                {
                    var valid = holds.K == true ? path : $"(and {path} {holds.Smt})";
                    foreach (int id in ids) _proof.VisitEvidence(id, new(valid, null));
                }
            resume?.Invoke();
            _outer = _proof._pointPaths;
            _proof._pointPaths = visits;
        }
    }

    // Run optional questions separately, after the proof and vacuity checks.
    // A symbolic visit alone may be impossible. Only a sat answer contributes
    // evidence, and a witness from any alias arrangement suffices.
    public void CollectPoints(HashSet<int> reached, HashSet<int>? undecided)
    {
        if (_pointPaths == null || _solver.CountWork) return;
        var groups = _pointPaths.Where(p => !p.Value.IsSubsetOf(reached)).ToArray();
        if (groups.Length == 0) return;
        string raw = _s.Defs.ToString();
        string? defs = null;
        List<int> AskPaths(List<int> asked, int timeout, string? sample = null)
        {
            var script = new StringBuilder($"(set-option :timeout {timeout})\n")
                .Append(sample ?? (defs ??= QuantifiedDefinitions(raw)));
            foreach (int i in asked)
                script.Append($"(push)\n(assert {groups[i].Key})\n(echo \"#{i}\")\n(check-sat)\n(pop)\n");
            try
            {
                var answers = Solve(script.ToString(), asked, "sat", out var failure);
                if (failure == null)
                {
                    List<int> open = [];
                    foreach (var (i, answer) in answers)
                        if (answer.Answer == "sat")
                            reached.UnionWith(groups[i].Value);
                        else if (answer.Answer == "unknown")
                            open.Add(i);
                    open.RemoveAll(i => groups[i].Value.IsSubsetOf(reached));
                    return open;
                }
            }
            catch (SolverFailure)
            {
                // A solver memory failure during optional coverage must not
                // replace the proof verdict. Cancellation still propagates.
            }
            // A failed or malformed batch supplies no usable answers.
            if (sample == null)
                foreach (int i in asked) undecided?.UnionWith(groups[i].Value);
            return [];
        }

        const int initialTimeout = 50;
        var pending = Enumerable.Range(0, groups.Length).ToList();
        // A rune scan starts at zero. On a one-unit text its only possible
        // callback is at zero, with the real category table and caller guards.
        // Only sat transfers. Retry every other path without these bounds.
        int sampleMs = 0;
        if (_runePredicates.Count != 0 && !_s.Nested)
        {
            var sample = new StringBuilder(raw);
            foreach (var x in _s.Quantifiers)
            {
                if (_runePredicates.Contains(x.Name))
                    sample.Append($"(assert (= {x.Hi} (_ bv1 32)))\n(assert (= {x.Q} (_ bv0 32)))\n")
                        .Append($"(assert (= {x.Name} (each_{x.Q} (_ bv0 32))))\n");
                else
                    sample.Append($"(assert (= {x.Name} {x.Real}))\n");
            }
            sampleMs = Math.Min(250, 5000 / pending.Count);
            AskPaths(pending, sampleMs, sample.ToString());
            pending.RemoveAll(i => groups[i].Value.IsSubsetOf(reached));
            if (pending.Count == 0) return;
        }
        pending = AskPaths(pending, initialTimeout);
        // Split the remaining allowance across open paths. Charge the
        // sample for every path it tried, including those it settled.
        if (pending.Count == 0) return;
        int budget = QueryPlan.MillisecondBudget(int.TryParse(Environment.GetEnvironmentVariable("PROVE_TIMEOUT"), out int t), t);
        int remaining = 10000 - sampleMs * groups.Length;
        int timeout = Math.Min(5000 - sampleMs, remaining / pending.Count);
        if (budget > 0) timeout = Math.Min(timeout, budget - initialTimeout - sampleMs);
        while (pending.Count > 0)
        {
            // Batch paths that can each add a new point. Reconsider overlapping
            // alternatives only if the previous batch left a gap.
            HashSet<int> scheduled = [];
            List<int> batch = [], deferred = [];
            foreach (int i in pending)
            {
                var ids = groups[i].Value;
                if (ids.IsSubsetOf(reached)) continue;
                if (ids.All(id => reached.Contains(id) || scheduled.Contains(id)))
                    deferred.Add(i);
                else
                {
                    batch.Add(i);
                    scheduled.UnionWith(ids);
                }
            }
            if (batch.Count == 0) break;
            foreach (int i in AskPaths(batch, timeout))
                undecided?.UnionWith(groups[i].Value);
            pending = deferred;
        }
    }
}

sealed partial record ProofResult
{
    public bool CoversLines(bool ok) => ok && !MustFail && ReachStatus == null && ReportedResult.StartsWith("proved");
    public bool IsLineFailure(Finding finding) => !MustFail && (ScopeFailure || finding.Answer == "sat");
    public string AnalysisName => Ref.M.HasAttribute(Ref.H, "NoEscapeAttribute") ? "NoEscape" : "Ownership";
}

// The same point IDs feed the editor stream and the optional MCP summary.
// Metadata handles are local to a module, especially for temporary specs.
sealed partial class CoverageIndex
{
    public readonly Module Target;
    public readonly List<SourceSpan> Points = [];
    readonly Dictionary<MethodDefinitionHandle, Dictionary<int, int>> _methods;

    readonly HashSet<int> _declarations = [];
    readonly Dictionary<MethodDefinitionHandle, AsyncCoverage> _asyncBodies = [];
    MethodDefinitionHandle SourceMethod(MethodDefinitionHandle h) =>
        _asyncBodies.TryGetValue(h, out var body) ? body.Source : h;

    public CoverageIndex(Module target, int[] widths, Proof probe)
    {
        Target = target;
        _probe = probe;
        _widths = widths;
        _methods = target.EditorPoints(Points, probe, _asyncBodies);
        foreach (var (h, offsets) in _methods)
        {
            _declarations.UnionWith(probe.Declarations(target, h, offsets));
            IndexBranches(target, h, offsets);
        }
    }

    public object EditorReport() => new { points = Points, declarations = _declarations.Order(), widths = _widths, branches = _branches.Select(b => new { point = b.Point, unmapped = b.Unmapped }) };

    public Dictionary<int, int>? For(MethodRef method) =>
        method.M == Target ? _methods.GetValueOrDefault(method.H) : null;

    // Store references into checks[] so assumptions, inputs and widths only
    // appear once. A failure overrides any hits at the same source location.
    readonly Dictionary<(string File, int Line), HashSet<(int Check, string Kind)>> _evidence = [];
    readonly int[] _widths;
    readonly HashSet<(int Width, int Point)> _undecided = [];
    readonly Dictionary<int, HashSet<int>> _proved = [];
    readonly Dictionary<int, HashSet<int>> _conditional = [];
    readonly Dictionary<int, HashSet<int>> _bounded = [];
    bool Proved(int id) => _widths.All(width => _proved.GetValueOrDefault(width)?.Contains(id) == true);
    bool Supported(int id, bool includeBounded) => _widths.All(width =>
        _proved.GetValueOrDefault(width)?.Contains(id) == true ||
        _conditional.GetValueOrDefault(width)?.Contains(id) == true ||
        includeBounded && _bounded.GetValueOrDefault(width)?.Contains(id) == true);
    bool Failed((string File, int Line) key) =>
        _evidence.TryGetValue(key, out var hits) && hits.Any(h => h.Kind == "failure");

    void Add(SourceSpan at, int check, string kind)
    {
        var key = (at.file, at.line);
        if (!_evidence.TryGetValue(key, out var hits)) _evidence[key] = hits = [];
        hits.Add((check, kind));
    }

    public void Record(ProofResult result, bool ok, bool conditional, int check)
    {
        if (result.CoversLines(ok))
        {
            if (result.UndecidedPoints != null)
                foreach (int point in result.UndecidedPoints)
                    if (point >= 0 && result.Reached?.Contains(point) != true)
                        _undecided.Add((result.Width, point));
            bool proved = !conditional && result.ReportedResult == "proved";
            void RecordPoints(HashSet<int>? ids, string kind)
            {
                if (ids == null) return;
                foreach (int id in ids)
                {
                    if (id >= 0) Add(Points[id], check, kind);
                    else
                    {
                        if (!_branchChecks.TryGetValue(id, out var checks)) _branchChecks[id] = checks = [];
                        checks.Add(check);
                    }
                    if (!proved) _limited.Add(id);
                }
                if (proved) RecordGuarantees(result, kind, ids);
                var evidence = proved ? _proved : result.ReportedResult == "proved" ? _conditional : _bounded;
                if (!evidence.TryGetValue(result.Width, out var hits)) evidence[result.Width] = hits = [];
                hits.UnionWith(ids);
            }
            RecordPoints(result.Reached, "symbolic");
            if (result.Analyzed != null) RecordPoints(result.Analyzed, result.AnalysisName);
        }
        else if (!ok)
        {
            foreach (var f in result.Found)
                if (For(f.At) != null && result.IsLineFailure(f) && f.At.M.SpanAt(f.At.H, Math.Max(f.Pc, 0)) is { } at)
                    Add(at, check, "failure");
        }
    }

    // Group by status and check to avoid repeating long signatures and
    // per-line objects in an agent's context.
    object FileReport(string file, IEnumerable<int> ids)
    {
        List<int> proved = [], partial = [], failed = [], unknown = [], undecided = [];
        var evidence = new Dictionary<(int Check, string Kind), List<int>>();
        foreach (var group in ids.GroupBy(id => Points[id].line).OrderBy(g => g.Key))
        {
            int line = group.Key;
            if (group.All(_declarations.Contains) && !Failed((file, line))) continue;
            if (!Failed((file, line)) && group.Any(id => !_declarations.Contains(id) &&
                _widths.Any(w => _undecided.Contains((w, id)) && _proved.GetValueOrDefault(w)?.Contains(id) != true)))
                undecided.Add(line);
            if (!_evidence.TryGetValue((file, line), out var hits))
            {
                unknown.Add(line);
                continue;
            }
            foreach (var hit in hits)
            {
                if (!evidence.TryGetValue(hit, out var lines)) evidence[hit] = lines = [];
                lines.Add(line);
            }
            if (hits.Any(h => h.Kind == "failure")) failed.Add(line);
            else if (group.All(id => _declarations.Contains(id) || Proved(id))) proved.Add(line);
            else partial.Add(line);
        }
        return new
        {
            file, proved, partial, failed, unknown, undecided,
            changed = _changed == null ? null : ids.Where(i => Changed(i) && !_declarations.Contains(i))
                .Select(i => Points[i].line).Distinct().Order().ToArray(),
            evidence = evidence.OrderBy(e => e.Key.Check).ThenBy(e => e.Key.Kind, StringComparer.Ordinal)
                .Select(e => new { check = e.Key.Check, kind = e.Key.Kind, lines = e.Value })
        };
    }

    public object Report(CoverageSummary summary) => new
    {
        assembly = Target.Name, available = summary.lines != 0, summary, mutationAnalysis = MutationReport,
        targets = Prioritize(summary.methods, 10),
        files = Enumerable.Range(0, Points.Count).GroupBy(id => Points[id].file)
            .OrderBy(g => g.Key, StringComparer.Ordinal).Select(g => FileReport(g.Key, g))
    };
}
