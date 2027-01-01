// Exercise the production file format and lookup path with erased contracts.
static class CacheChecks
{
    public static void Run()
    {
        // Count bytes as written, including the line separator before each
        // key. A partial record and an extra complete key must both fail.
        foreach (int keys in new[] { 0, 1, 2, 100_000, int.MaxValue })
        {
            long bytes = 64L + 1 + 64 + keys * 65L;
            if (QueryPlan.ReadCache(bytes, keys) != (keys > 0) ||
                QueryPlan.ReadCache(bytes, keys - 1) || QueryPlan.ReadCache(bytes - 1, keys) ||
                QueryPlan.ReadCache(bytes + 1, keys))
                throw new Exception($"Wrong cache file boundary for {keys} keys");
        }

        var dir = Directory.CreateTempSubdirectory();
        string file = Path.Combine(dir.FullName, "proof.cache");
        string solver = Path.Combine(dir.FullName, "solver");
        string[] names = ["DOTNETPROVE_CACHE_FILE", "DOTNETPROVE_CACHE_CONTEXT", "PROVE_KEEP"];
        var saved = names.ToDictionary(name => name, Environment.GetEnvironmentVariable);
        try
        {
            Environment.SetEnvironmentVariable("DOTNETPROVE_CACHE_FILE", file);
            Environment.SetEnvironmentVariable("DOTNETPROVE_CACHE_CONTEXT", "first");
            Environment.SetEnvironmentVariable("PROVE_KEEP", null);
            File.WriteAllText(solver, "version 1");
            Guid cliVersion = typeof(CacheChecks).Assembly.ManifestModule.ModuleVersionId;
            SolverCache Open() => SolverCache.Open(solver, cliVersion) ?? throw new Exception("Disk cache unavailable");

            var cache = Open();
            const string script = "(assert false)\n(check-sat)";
            const string other = "(assert true)\n(check-sat)";
            string Check(bool hit, string query = script, int width = 64, string answer = "unsat")
            {
                if (cache.TryReuse(query, width, answer, out var key) != hit)
                    throw new Exception($"Expected cache hit={hit} for {width} {answer} {query}");
                return key;
            }

            cache.Record(Check(false));
            Check(true);
            cache.Save();
            cache = SolverCache.Open(solver, Guid.NewGuid()) ?? throw new Exception("Disk cache unavailable");
            Check(false);
            cache = Open();
            Check(false, other);
            Check(false, width: 32);
            Check(false, answer: "sat");
            Check(true);
            Check(true);

            Environment.SetEnvironmentVariable("DOTNETPROVE_CACHE_CONTEXT", "second");
            cache = Open();
            Check(false);
            Environment.SetEnvironmentVariable("DOTNETPROVE_CACHE_CONTEXT", "first");
            File.WriteAllText(solver, "version 2");
            cache = Open();
            Check(false);
            File.WriteAllText(solver, "version 1");

            // Keep the actual entry intact and damage only its checksum.
            byte[] original = File.ReadAllBytes(file);
            byte[] damaged = (byte[])original.Clone();
            damaged[0] ^= 1;
            File.WriteAllBytes(file, damaged);
            cache = Open();
            Check(false);
            File.WriteAllBytes(file, original);

            // Leave the old key untouched until the live set is full.
            // It still hits, but only the new keys survive the next save.
            cache = Open();
            for (int i = 0; i < 100_000; i++)
                cache.Record(Check(false, i.ToString()));
            Check(true);
            cache.Record(Check(false, other));
            Check(false, other);
            cache.Save();
            cache = Open();
            Check(false);
            Check(true, "0");
            Check(true, "99999");
            cache.Save();
            cache = Open();
            Check(true, "0");
            Check(false, "1");
            Console.WriteLine("ok   cache identity, full cache hits and live key retention");
        }
        finally
        {
            foreach (var (name, value) in saved) Environment.SetEnvironmentVariable(name, value);
            dir.Delete(recursive: true);
        }
    }
}
