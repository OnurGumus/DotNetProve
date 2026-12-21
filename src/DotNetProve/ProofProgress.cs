using System.Text.Json;

// The MCP parent may need to stop this process in the middle of a solver
// query. Journal independent results as each worker finishes. A caller
// still waiting for dependency checks must never appear as proved.
sealed class ProofProgress : IDisposable
{
    public const string Variable = "DOTNETPROVE_MCP_PROGRESS";
    readonly StreamWriter _output;

    ProofProgress(string path) =>
        _output = new StreamWriter(new FileStream(path, FileMode.CreateNew, FileAccess.Write)) { AutoFlush = true };

    public static ProofProgress? Open() => Environment.GetEnvironmentVariable(Variable) is { Length: > 0 } path
        ? new(path) : null;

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
