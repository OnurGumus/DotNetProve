using System.Diagnostics;
using System.Text;

namespace ProofExport;

// All tree surgery happens in a private index. Only update-ref at the very
// end can make the new commits reachable from a branch.
sealed class Git
{
    public static readonly UTF8Encoding Utf8 = new(false, true);
    readonly string? root, index, objects;
    public Git(string temp, bool preview)
    {
        root = Directory.GetCurrentDirectory();
        root = Line("rev-parse", "--show-toplevel");
        index = Path.Combine(temp, "index");
        if (preview)
        {
            // git diff needs real trees even in a preview. Read existing objects
            // through an alternate and write all new ones to the temporary store.
            string store = Line("rev-parse", "--path-format=absolute", "--git-path", "objects");
            objects = Path.Combine(temp, "objects");
            Directory.CreateDirectory(Path.Combine(objects, "info"));
            File.WriteAllText(Path.Combine(objects, "info", "alternates"), store + "\n", Utf8);
        }
    }

    public string Line(params string[] args) => Run(args).TrimEnd('\r', '\n');

    public string Run(string[] args, string? input = null, bool privateIndex = false, string[]? author = null)
    {
        var info = new ProcessStartInfo("git")
        {
            WorkingDirectory = root,
            UseShellExecute = false,
            RedirectStandardInput = true,
            RedirectStandardError = true,
            RedirectStandardOutput = true
        };
        foreach (string arg in args) info.ArgumentList.Add(arg);
        if (privateIndex) info.Environment["GIT_INDEX_FILE"] = index;
        if (objects != null) info.Environment["GIT_OBJECT_DIRECTORY"] = objects;
        if (author != null)
        {
            info.Environment["GIT_AUTHOR_NAME"] = author[0];
            info.Environment["GIT_AUTHOR_EMAIL"] = author[1];
            info.Environment["GIT_AUTHOR_DATE"] = author[2];
        }
        using var git = Process.Start(info) ?? throw new IOException("Could not start git.");
        var error = git.StandardError.ReadToEndAsync();
        using var bytes = new MemoryStream();
        var copy = git.StandardOutput.BaseStream.CopyToAsync(bytes);
        if (input != null) git.StandardInput.BaseStream.Write(Utf8.GetBytes(input));
        git.StandardInput.Close();
        git.WaitForExit();
        copy.GetAwaiter().GetResult();
        if (git.ExitCode != 0)
            throw new InvalidOperationException($"git {args[0]} failed. {error.Result.Trim()}");
        // A diff can include unrelated non-UTF-8 text. Only the preview may
        // substitute undecodable characters, never paths or source blobs.
        var encoding = args[0] == "diff" ? Encoding.UTF8 : Utf8;
        return encoding.GetString(bytes.GetBuffer(), 0, (int)bytes.Length);
    }

    public record Change(string Mode, string? Old, string New, string Path);

    public IEnumerable<Change> Changes(string fork, string commit)
    {
        string[] raw = Run(["diff-tree", "--no-commit-id", "--raw", "--no-abbrev", "-r", "-M", "-z",
                            fork, commit, "--"]).Split('\0');
        for (int i = 0; i < raw.Length - 1;)
        {
            string[] fields = raw[i++].Split(' ');
            string path = raw[i++];
            if (fields[4].StartsWith('R')) path = raw[i++];
            if (fields[1] is not ("100644" or "100755")) continue; // leave deletions, links and gitlinks as-is
            string? old = fields[0] is ":100644" or ":100755" ? fields[2] : null;
            if (old != fields[3]) yield return new(fields[1], old, fields[3], path);
        }
    }

    public string Tree(string commit, Dictionary<Change, string?> replacements)
    {
        Run(["read-tree", commit], privateIndex: true);
        var entries = new StringBuilder();
        foreach (var (change, content) in replacements)
        {
            string mode = content == null ? "0" : change.Mode;
            string oid = content == null ? new string('0', commit.Length)
                : Run(["hash-object", "-w", "--stdin"], content).Trim();
            entries.Append($"{mode} {oid}\t{change.Path}\0");
        }
        if (entries.Length != 0) Run(["update-index", "-z", "--index-info"], entries.ToString(), true);
        return Run(["write-tree"], privateIndex: true).Trim();
    }

    public void Checkout(string directory) =>
        Run(["checkout-index", "--all", "--prefix=" + directory.Replace('\\', '/') + "/"], privateIndex: true);
}
