using System.Diagnostics;
using System.Text.Json;
using System.Text.RegularExpressions;

// Store source-independent method identities so moving a method or building
// under a different checkout path does not introduce a regression.
sealed record CoverageBaseline(int version, string assembly, int[] widths, string? selection, BaselineRow[] methods)
{
    public static CoverageBaseline Create(string target, Options options, CoverageSummary summary) =>
        new(1, target, options.Widths.Distinct().Order().ToArray(), options.Only,
            summary.methods.Select(m => new BaselineRow(m.metric.method, m.metric.covered, m.metric.lines,
                m.branches.covered, m.branches.total, m.metric.crap)).ToArray());

    public static CoverageBaseline Read(string path, string target, Options options)
    {
        var data = JsonSerializer.Deserialize<CoverageBaseline>(File.ReadAllText(path));
        if (data == null || data.version != 1 || data.assembly != target || data.selection != options.Only ||
            data.widths == null || !data.widths.SequenceEqual(options.Widths.Distinct().Order()) ||
            data.methods is not { Length: > 0 } || data.methods.Any(m => m == null || !m.Valid()) ||
            data.methods.DistinctBy(m => m.method).Count() != data.methods.Length)
            throw new ArgumentException("Invalid or incompatible coverage baseline. Check assembly, selection and widths.");
        return data;
    }

    public void Save(string path)
    {
        if (methods.Length == 0) throw new ArgumentException("Cannot save an empty coverage baseline.");
        string temp = path + "." + Guid.NewGuid().ToString("N") + ".tmp";
        try
        {
            File.WriteAllText(temp, JsonSerializer.Serialize(this, new JsonSerializerOptions { WriteIndented = true }) + "\n");
            File.Move(temp, path, true);
        }
        finally { File.Delete(temp); }
    }

    public List<string> Compare(CoverageBaseline previous)
    {
        var prior = previous.methods.ToDictionary(m => m.method);
        List<string> regressions = [];
        foreach (var row in methods)
        {
            if (!prior.TryGetValue(row.method, out var old))
            {
                if (row.covered < row.lines || row.hits < row.branches)
                    regressions.Add($"{row.method} new method has coverage gaps ({row.covered}/{row.lines} lines, {row.hits}/{row.branches} branches)");
                continue;
            }
            if ((long)row.covered * old.lines < (long)old.covered * row.lines)
                regressions.Add($"{row.method} lines {old.covered}/{old.lines} -> {row.covered}/{row.lines}");
            if (row.branches > 0 && (old.branches == 0 ? row.hits < row.branches :
                (long)row.hits * old.branches < (long)old.hits * row.branches))
                regressions.Add($"{row.method} branches {old.hits}/{old.branches} -> {row.hits}/{row.branches}");
            if (row.crap > old.crap)
                regressions.Add(FormattableString.Invariant($"{row.method} CRAP {old.crap:0.####} -> {row.crap:0.####}"));
        }
        return regressions;
    }
}

sealed record BaselineRow(string method, int covered, int lines, int hits, int branches, decimal crap)
{
    public bool Valid() => !string.IsNullOrWhiteSpace(method) && lines > 0 && covered >= 0 && covered <= lines
        && hits >= 0 && hits <= branches && crap >= 1;
}

sealed partial class Module
{
    public void CheckCoverageSources(HashSet<string> files)
    {
        if (PortablePdb() is not { } pdb) return;
        foreach (var handle in pdb.Documents)
        {
            string path = SourcePath(pdb, handle);
            if (files.Contains(path) && FindSource(pdb.GetDocument(handle), pdb)?.Path != path)
                throw new ArgumentException($"Source differs from the PDB or is unavailable: {path}. Rebuild before --diff.");
        }
    }
}

sealed partial class CoverageIndex
{
    HashSet<int>? _changed;
    bool Changed(int id) => _changed == null || _changed.Contains(id);

    public void SelectChanges(string revision)
    {
        string root = Environment.CurrentDirectory;
        string Git(params string[] args)
        {
            var info = new ProcessStartInfo("git")
            {
                WorkingDirectory = root, UseShellExecute = false, RedirectStandardOutput = true, RedirectStandardError = true
            };
            info.ArgumentList.Add("--literal-pathspecs");
            foreach (string arg in args) info.ArgumentList.Add(arg);
            using var git = Process.Start(info) ?? throw new IOException("Cannot start git.");
            var errors = git.StandardError.ReadToEndAsync();
            string text = git.StandardOutput.ReadToEnd();
            git.WaitForExit();
            if (git.ExitCode != 0) throw new ArgumentException($"git {args[0]} failed. {errors.Result.Trim()}");
            return text;
        }
        root = Git("rev-parse", "--show-toplevel").TrimEnd('\r', '\n');
        string commit = Git("rev-parse", "--verify", "--end-of-options", revision + "^{commit}").Trim();
        var modified = Git("diff", "--no-ext-diff", "--no-textconv", "--no-renames", "--name-only", "-z", commit, "--")
            .Split('\0', StringSplitOptions.RemoveEmptyEntries).ToHashSet(StringComparer.Ordinal);
        var added = Git("ls-files", "--others", "--exclude-standard", "-z")
            .Split('\0', StringSplitOptions.RemoveEmptyEntries).ToHashSet(StringComparer.Ordinal);
        _changed = [];
        // A stale PathMap document keeps its virtual name (e.g. /_/A.cs)
        // when source recovery fails. Validate before filtering external paths.
        Target.CheckCoverageSources(Points.Select(p => p.file).ToHashSet());
        bool mapped = false;
        foreach (var file in Enumerable.Range(0, Points.Count).GroupBy(i => Points[i].file))
        {
            string path = Path.GetRelativePath(root, file.Key).Replace(Path.DirectorySeparatorChar, '/');
            if (path.StartsWith("../", StringComparison.Ordinal) || Path.IsPathRooted(path)) continue;
            mapped = true;
            if (added.Contains(path)) { _changed.UnionWith(file); continue; }
            if (!modified.Contains(path)) continue;
            string patch = Git("diff", "--no-ext-diff", "--no-textconv", "--text", "--no-color", "--no-renames",
                "--unified=0", "--inter-hunk-context=0", commit, "--", path);
            foreach (Match hunk in Regex.Matches(patch, @"(?m)^@@ -[0-9]+(?:,[0-9]+)? \+([0-9]+)(?:,([0-9]+))? @@"))
            {
                int start = int.Parse(hunk.Groups[1].Value);
                int length = hunk.Groups[2].Success ? int.Parse(hunk.Groups[2].Value) : 1;
                if (length == 0) continue;
                foreach (int id in file)
                {
                    var point = Points[id];
                    if (point.line < (long)start + length && point.endLine >= start) _changed.Add(id);
                }
            }
        }
        if (!mapped) throw new ArgumentException("No mapped source files in this Git worktree. Check the assembly and PDB.");
    }
}
