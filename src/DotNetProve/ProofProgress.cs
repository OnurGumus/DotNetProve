using System.Text.Json;

// The MCP parent may need to stop this process in the middle of a solver
// query. Journal results once their dependencies have also been verified.
sealed class ProofProgress : IDisposable
{
    public const string Variable = "DOTNETPROVE_MCP_PROGRESS";
    readonly StreamWriter _output;
    readonly Dictionary<(MethodRef, int), HashSet<string>> _verified = [];
    readonly Dictionary<(MethodRef, int), List<ProofResult>> _waiting = [];

    ProofProgress(string path) =>
        _output = new StreamWriter(new FileStream(path, FileMode.CreateNew, FileAccess.Write)) { AutoFlush = true };

    public static ProofProgress? Open() => Environment.GetEnvironmentVariable(Variable) is { Length: > 0 } path
        ? new(path) : null;

    // A slow sibling can outlive both a rule and its constructor checks.
    // Release callers in dependency order within each width. Cycles cannot
    // enter _verified and stay pending until the normal recursion pass.
    public void Finish(ProofResult result, Func<ProofResult, object> describe)
    {
        lock (_output)
        {
            var ready = new Queue<ProofResult>();
            ready.Enqueue(result);
            while (ready.TryDequeue(out var row))
            {
                var dependencies = row.Relies.Union(row.Boundaries);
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
                var assumptions = new HashSet<string>(row.Opaque);
                foreach (var dependency in dependencies)
                    assumptions.UnionWith(_verified[(dependency, row.Width)]);
                Write(row.Ref, row.Width, describe(row with { Opaque = assumptions }));
                if (row.Result != "proved") continue;
                _verified[(row.Ref, row.Width)] = assumptions;
                if (_waiting.Remove((row.Ref, row.Width), out var waiting))
                    foreach (var caller in waiting) ready.Enqueue(caller);
            }
        }
    }

    public void Write(MethodRef method, int width, object? check = null, bool pending = false)
    {
        string line = JsonSerializer.Serialize(new
        {
            assembly = method.M.Name, signature = method.Key, width, check, pending
        });
        lock (_output) _output.WriteLine(line);
    }

    public void Dispose() => _output.Dispose();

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
            checks = states.Values.Select(r => r.GetProperty("check")).Where(c => c.ValueKind == JsonValueKind.Object),
            running = unfinished.Where(r => !r.GetProperty("pending").GetBoolean()).Select(Describe),
            pendingDependencies = unfinished.Where(r => r.GetProperty("pending").GetBoolean()).Select(Describe)
        });
    }
}
