using System.Security.Cryptography;
using System.Text;

// Private to an editor check of one built assembly. Always reconstruct the
// obligations from the current IL, including calls and assumed contracts.
// Cache only complete successes. For obligations that means all unsat.
// For reachability it means all sat. Keep the two namespaces disjoint.
sealed class SolverCache
{
    const int MaxEntries = 100_000;
    readonly string file, context;
    readonly HashSet<string> previous = new(), current = new();
    int reused, asked;

    public static SolverCache? Open(string solver)
    {
        string? file = Environment.GetEnvironmentVariable("DOTNETPROVE_CACHE_FILE");
        if (!SolverProtocol.CanPersist(!string.IsNullOrEmpty(file), Path.IsPathFullyQualified(file ?? ""),
                !string.IsNullOrEmpty(Environment.GetEnvironmentVariable("PROVE_KEEP"))))
            return null;
        try
        {
            return new SolverCache(file!, solver);
        }
        catch (Exception e) when (e is IOException or UnauthorizedAccessException)
        {
            Console.Error.WriteLine("Proof cache unavailable: " + e.Message);
            return null;
        }
    }

    static string Digest(string text) => Convert.ToHexString(SHA256.HashData(Encoding.UTF8.GetBytes(text)));

    SolverCache(string file, string solver)
    {
        this.file = file;
        using var binary = File.OpenRead(solver);
        string version = typeof(SolverCache).Assembly.ManifestModule.ModuleVersionId.ToString();
        context = Digest(string.Join("\n", version, Convert.ToHexString(SHA256.HashData(binary)),
            Environment.Version, Environment.GetEnvironmentVariable("DOTNETPROVE_CACHE_CONTEXT")));
        var info = new FileInfo(file);
        if (!info.Exists || !QueryPlan.ReadCache(info.Length, MaxEntries)) return;
        string text = File.ReadAllText(file);
        if (text.Length < 130 || text[64] != '\n' || text[..64] != Digest(text[65..])) return;
        var lines = text[65..].Split('\n');
        if (lines[0] != context) return;
        foreach (string line in lines.Skip(1))
            if (line.Length == 64) previous.Add(line);
    }

    public bool TryReuse(string script, int width, string answer, out string key)
    {
        key = Digest($"{width}\n{answer}\n{script}");
        lock (current)
        {
            asked++;
            int reuse = QueryPlan.Reuse(previous.Contains(key), current.Contains(key), current.Count, MaxEntries);
            if (reuse == 0) return false;
            if (reuse == 2) current.Add(key);
            reused++;
            return true;
        }
    }

    public void Record(string key)
    {
        lock (current)
            if (current.Count < MaxEntries) current.Add(key);
    }

    public void Save()
    {
        Console.Error.WriteLine($"Proof cache: reused {reused} of {asked} solver requests.");
        // Keep only this run's live keys. No models, source or diagnostics.
        if (previous.SetEquals(current)) return;
        string temp = file + "." + Path.GetRandomFileName();
        try
        {
            string body = context + "\n" + string.Join("\n", current);
            File.WriteAllText(temp, Digest(body) + "\n" + body);
            File.Move(temp, file, overwrite: true);
        }
        catch (Exception e) when (e is IOException or UnauthorizedAccessException)
        {
            Console.Error.WriteLine("Could not save proof cache: " + e.Message);
            try { File.Delete(temp); } catch (Exception ex) when (ex is IOException or UnauthorizedAccessException) { }
        }
    }
}
