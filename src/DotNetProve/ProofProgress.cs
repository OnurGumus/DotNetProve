using System.Text.Json;

// The MCP parent may need to stop this process in the middle of a solver
// query. Journal results once their dependencies have also been verified.
sealed class ProofProgress : IDisposable
{
    public const string Variable = "DOTNETPROVE_MCP_PROGRESS";
    readonly object _lock = new();
    readonly StreamWriter? _output;
    readonly Action<ProofResult>? _finished;
    // The assumptions each verified method passes on to its callers.
    readonly Dictionary<(MethodRef, int), (OpaqueUses Opaque, HashSet<MethodRef> Trusted, HashSet<TrustedAssume> Assumed)> _verified = [];
    readonly Dictionary<(MethodRef, int), List<ProofResult>> _waiting = [];

    ProofProgress(string? path, Action<ProofResult>? finished)
    {
        if (path != null) _output = new StreamWriter(new FileStream(path, FileMode.CreateNew, FileAccess.Write)) { AutoFlush = true };
        _finished = finished;
    }

    static string? Journal => Environment.GetEnvironmentVariable(Variable) is { Length: > 0 } path ? path : null;
    public static bool HasJournal => Journal != null;

    // finished receives each final result once, one at a time.
    public static ProofProgress? Open(Action<ProofResult>? finished) =>
        Journal is null && finished is null ? null : new(Journal, finished);

    public void Locked(Action action)
    {
        lock (_lock) action();
    }

    // A slow sibling can outlive both a rule and its constructor checks.
    // Release callers in dependency order within each width. Cycles cannot
    // enter _verified and stay pending until the normal recursion pass.
    public void Finish(ProofResult result, Func<ProofResult, (object, bool)> describe)
    {
        lock (_lock)
        {
            var ready = new Queue<ProofResult>();
            ready.Enqueue(result);
            while (ready.TryDequeue(out var row))
            {
                // Self calls already had their induction check on the first pass.
                var dependencies = row.Relies.Union(row.Boundaries).Where(d => d != row.Ref);
                var missing = dependencies.FirstOrDefault(d => !_verified.ContainsKey((d, row.Width)));
                if (missing != null)
                {
                    var key = (missing, row.Width);
                    if (!_waiting.TryGetValue(key, out var callers)) _waiting[key] = callers = [];
                    callers.Add(row);
                    if (ReferenceEquals(row, result)) Write(row.Ref, row.Width, pending: true);
                    continue;
                }

                // Keep the actual proof results untouched for the final report.
                var opaque = new OpaqueUses(row.OpaqueCalls);
                var trusted = new HashSet<MethodRef>(row.Trusted);
                var assumed = new HashSet<TrustedAssume>(row.Assumed);
                foreach (var dependency in dependencies)
                {
                    var passed = _verified[(dependency, row.Width)];
                    opaque.Include(passed.Opaque);
                    trusted.UnionWith(passed.Trusted);
                    assumed.UnionWith(passed.Assumed);
                }
                // A recursive method relies on its own contract as well.
                if (row.Relies.Contains(row.Ref) || row.Boundaries.Contains(row.Ref)) assumed.UnionWith(row.HiddenAssumes);
                var final = (row with { OpaqueCalls = opaque, Trusted = trusted, Assumed = assumed }).WithoutTrustedAssumes();
                Publish(final, describe);
                if (final.Result != "proved") continue;
                _verified[(row.Ref, row.Width)] = (opaque, trusted, [.. assumed, .. row.HiddenAssumes]);
                if (_waiting.Remove((row.Ref, row.Width), out var waiting))
                    foreach (var caller in waiting) ready.Enqueue(caller);
            }
        }
    }

    public HashSet<MethodRef> Pending(int width) =>
        _waiting.Values.SelectMany(rows => rows).Where(r => r.Width == width).Select(r => r.Ref).ToHashSet();

    // Mutual induction can only release a cycle as a group. The first-pass
    // rows still in _waiting are provisional. Use the latest results instead,
    // including every contract and object check the group depends on.
    public void FinishRecheck(ProofResult result, List<ProofResult> done, HashSet<MethodRef> waiting,
        Func<MethodRef, bool> needsRecheck, Action<List<ProofResult>> resolve, Func<ProofResult, (object, bool)> describe)
    {
        var rows = done.Where(d => d.Width == result.Width).ToDictionary(d => d.Ref);
        var ready = new HashSet<MethodRef>();
        foreach (var method in waiting)
        {
            if (ready.Contains(method)) continue;
            var group = new HashSet<MethodRef>();
            var stack = new Stack<MethodRef>();
            stack.Push(method);
            while (stack.TryPop(out var next))
            {
                if (ready.Contains(next) || !group.Add(next)) continue;
                if (needsRecheck(next) || !rows.TryGetValue(next, out var row))
                {
                    group.Clear();
                    break;
                }
                foreach (var dependency in row.Relies.Union(row.Boundaries)) stack.Push(dependency);
            }
            ready.UnionWith(group);
        }
        // Use the normal dependency and assumption rules on a copy.
        var complete = rows.Values.Where(d => ready.Contains(d.Ref))
            .Select(d => d with { OpaqueCalls = new(d.OpaqueCalls), Trusted = new(d.Trusted), Assumed = new(d.Assumed) }).ToList();
        resolve(complete);
        foreach (var row in complete)
            if (waiting.Remove(row.Ref)) Locked(() => Publish(row, describe));
        if (waiting.Contains(result.Ref)) Write(result.Ref, result.Width, pending: true);
    }

    void Publish(ProofResult result, Func<ProofResult, (object, bool)> describe)
    {
        if (_output != null)
        {
            var (check, hidden) = describe(result);
            Write(result.Ref, result.Width, check, hidden: hidden);
        }
        _finished?.Invoke(result);
    }

    // The full report leaves hidden checks out, so a partial one must as well.
    public void Write(MethodRef method, int width, object? check = null, bool pending = false, bool hidden = false)
    {
        if (_output == null) return;
        string line = JsonSerializer.Serialize(new
        {
            assembly = method.M.Name, signature = method.Key, width, check, pending, hidden
        });
        lock (_lock) _output.WriteLine(line);
    }

    public void Dispose() => _output?.Dispose();

    public static JsonElement Partial(string path, string error)
    {
        var states = new Dictionary<(string?, string?, int), JsonElement>();
        if (File.Exists(path))
        {
            foreach (string line in File.ReadLines(path))
            {
                JsonElement row;
                try { row = JsonSerializer.Deserialize<JsonElement>(line); }
                // A killed writer can leave a truncated last line.
                catch (JsonException) { break; }
                states[(row.GetProperty("assembly").GetString(), row.GetProperty("signature").GetString(),
                    row.GetProperty("width").GetInt32())] = row;
            }
        }
        var unfinished = states.Values.Where(r => r.GetProperty("check").ValueKind == JsonValueKind.Null);
        object Describe(JsonElement r) => new
        {
            assembly = r.GetProperty("assembly"), signature = r.GetProperty("signature"), width = r.GetProperty("width")
        };
        return JsonSerializer.SerializeToElement(new
        {
            expectationsMet = false, partial = true, timedOut = true, error,
            checks = states.Values.Where(r => !r.GetProperty("hidden").GetBoolean()).Select(r => r.GetProperty("check")).Where(c => c.ValueKind == JsonValueKind.Object),
            running = unfinished.Where(r => !r.GetProperty("pending").GetBoolean()).Select(Describe),
            pendingDependencies = unfinished.Where(r => r.GetProperty("pending").GetBoolean()).Select(Describe)
        });
    }
}
