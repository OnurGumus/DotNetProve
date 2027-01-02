using System.ComponentModel;
using System.Diagnostics;
using System.Text.RegularExpressions;
using System.Xml;

namespace ProofExport;

static class Export
{
    public const string Usage = "dotnet prove export --base <ref> --branch <new-branch> [--dry-run] [--squash [--message <text>]] [--project <path> | --no-verify]";

    public static int Run(string[] args)
    {
        if (args is ["-h" or "--help"])
        {
            Console.WriteLine(Usage + """

                Export committed changes since the merge base with HEAD. Omit new
                proof annotations and empty commits. Never push or switch branches.
                --dry-run     Preview each diff without creating a branch or running builds.
                --squash      Export only the final snapshot as one commit.
                --message     Set the squash commit message (default: the new branch name).
                --project     Build and test this repository-relative project or solution.
                --no-verify   Skip the build and test of the exported tip.
                Use only in trusted repositories. Review the diff and commit messages.
                """);
            return 0;
        }
        string? from = null, branch = null, message = null, project = null;
        bool dryRun = false, squash = false, verify = true;
        try
        {
            for (int i = 0; i < args.Length; i++)
            {
                string a = args[i];
                string Next() => i + 1 < args.Length && !args[i + 1].StartsWith('-') && !string.IsNullOrWhiteSpace(args[i + 1])
                    ? args[++i] : throw new ArgumentException($"{a} needs a value");
                switch (a)
                {
                    case "--base": from = Next(); break;
                    case "--branch": branch = Next(); break;
                    case "--message": message = Next(); break;
                    case "--project": project = Next(); break;
                    case "--squash": squash = true; break;
                    case "--dry-run": dryRun = true; break;
                    case "--no-verify": verify = false; break;
                    default: throw new ArgumentException($"unknown option {a}");
                }
            }
            if (from == null || branch == null && !dryRun || message != null && !squash || !verify && project != null)
                throw new ArgumentException(Usage);
            var temp = Directory.CreateTempSubdirectory("dotnet-prove-export-");
            try
            {
                var git = new Git(temp.FullName, dryRun);
                string target = "refs/heads/" + branch;
                if (branch != null)
                {
                    if (git.Line("check-ref-format", "--branch", branch) != branch)
                        throw new ArgumentException("use a literal branch name");
                    if (git.Line("for-each-ref", "--format=%(refname)", target).Length != 0)
                        throw new ArgumentException($"branch {branch} already exists");
                }
                string head = git.Line("rev-parse", "--verify", "HEAD^{commit}");
                string other = git.Line("rev-parse", "--verify", "--end-of-options", from + "^{commit}");
                string fork = git.Line("merge-base", other, head);
                if (fork == head) throw new ArgumentException("no commits to export since the branch point");
                string[] commits = squash ? [head] : git.Line("rev-list", "--reverse", "--parents", $"{fork}..{head}").Split('\n');
                if (!squash && commits.Any(line => line.Count(c => c == ' ') != 1))
                    throw new ArgumentException("history contains a merge. Use --squash to export the final snapshot.");

                Console.WriteLine($"{(dryRun ? "Preview" : "Export")} {fork[..10]}..{head[..10]} (committed files only)");
                string parent = fork, previous = git.Line("rev-parse", fork + "^{tree}");
                int count = 0;
                var blobs = new Dictionary<string, string>();
                string Read(string oid)
                {
                    if (!blobs.TryGetValue(oid, out string? value)) blobs[oid] = value = git.Run(["cat-file", "blob", oid]);
                    return value;
                }
                foreach (string line in commits)
                {
                    string commit = line.Split(' ')[0];
                    string[] meta = git.Run(["show", "-s", "--no-show-signature", "--format=format:%an%x00%ae%x00%aI%x00%B", commit])
                        .Split('\0', 4);
                    string body = squash ? message ?? branch ?? "Export changes" : meta[3];
                    string tree = CleanTree(git, fork, commit, Read);
                    if (tree == previous)
                    {
                        Console.WriteLine($"  omit {commit[..10]} (empty after export)");
                        continue;
                    }
                    Console.WriteLine($"  keep {commit[..10]} {body.Split('\n')[0]}");
                    string diff = git.Run(["diff", "--no-ext-diff", "--no-textconv", "--no-color", previous, tree, "--"]);
                    if (MentionsProof(body))
                        Console.Error.WriteLine("    Review the commit message for proof references. Use --squash --message to replace it.");
                    if (diff.Split('\n').Any(s => s.StartsWith('+') && MentionsProof(s)))
                        Console.Error.WriteLine("    Review remaining proof references in the added lines. Comments, strings and custom tooling are preserved.");
                    if (dryRun) Console.Write(diff);
                    else
                        parent = git.Run(["commit-tree", tree, "-p", parent], body, author: squash ? null : meta).Trim();
                    previous = tree;
                    count++;
                }
                if (count == 0 || dryRun)
                {
                    Console.WriteLine($"{count} commit(s) to export. No branch created.");
                    return 0;
                }
                if (verify)
                {
                    string checkout = temp.CreateSubdirectory("checkout").FullName;
                    git.Checkout(checkout);
                    Verify(checkout, project);
                }
                else Console.WriteLine("Skipped build and tests (--no-verify).");

                // A concurrent export cannot overwrite a branch created since our check.
                git.Run(["update-ref", "--no-deref", target, parent, new string('0', parent.Length)]);
                Console.WriteLine($"Created {branch} with {count} commit(s). Review the changes and commit messages before pushing.");
                return 0;
            }
            finally { temp.Delete(true); }
        }
        catch (Exception e) when (e is ArgumentException or InvalidOperationException or IOException
            or InvalidDataException or Win32Exception or UnauthorizedAccessException or XmlException)
        {
            Console.Error.WriteLine("export: " + e.Message);
            return 1;
        }
    }

    static bool MentionsProof(string text) =>
        Regex.IsMatch(text, @"\bdotnet[ -]?prove\b|\bCONTRACTS_FULL\b|\bProve(Fails|Attribute)?\b|\b(NoAlloc|NoEscape|NoOverflow|NoThrow|MustThrow|Throws|EquivalentTo|Deterministic|OpaqueDeterministic|Trusted|AssumeContract|ContractModel|StatefulModel|Reachable)(Attribute)?\b|\bContract\.(Requires|Ensures|Invariant)\b",
            RegexOptions.IgnoreCase | RegexOptions.CultureInvariant);

    // Always compare each input snapshot to the same fork. Comparing to the
    // preceding *source* commit would let its annotations reappear later.
    static string CleanTree(Git git, string fork, string commit, Func<string, string> read)
    {
        var changes = git.Changes(fork, commit).ToList();
        var replacements = new Dictionary<Git.Change, string?>();
        var removed = new HashSet<string>(StringComparer.Ordinal);
        foreach (var change in changes.OrderBy(c => IsProject(c.Path)))
        {
            bool project = IsProject(change.Path);
            string ext = Path.GetExtension(change.Path).ToLowerInvariant();
            if (!project && ext is not (".cs" or ".fs")) continue;
            try
            {
                string? before = change.Old == null ? null : read(change.Old).TrimStart('\uFEFF');
                string raw = read(change.New);
                string text = raw.TrimStart('\uFEFF');
                if (text.Contains('\0')) throw new InvalidDataException("expected UTF-8 source");
                string? cleaned = project ? Projects.Clean(change.Path, text, before, removed)
                    : Sources.Clean(text, before, ext == ".fs");
                if (cleaned == text) continue;
                Console.WriteLine($"    {(cleaned == null ? "omit " : "clean")} {change.Path}");
                if (cleaned == null) removed.Add(change.Path);
                replacements[change] = cleaned == null ? null : raw[..(raw.Length - text.Length)] + cleaned;
            }
            catch (Exception e) when (e is InvalidDataException or XmlException or ArgumentException)
            {
                throw new InvalidDataException($"{commit[..10]} {change.Path}: {e.Message}", e);
            }
        }
        return git.Tree(commit, replacements);
    }

    static bool IsProject(string path) =>
        Path.GetExtension(path).ToLowerInvariant() is ".fsproj" or ".csproj" or ".props" or ".targets";

    static void Verify(string directory, string? project)
    {
        if (project == null)
        {
            var files = Directory.GetFiles(directory);
            var solutions = files.Where(p => Path.GetExtension(p) is ".sln" or ".slnx").ToArray();
            var choices = solutions.Length == 0
                ? files.Where(p => Path.GetExtension(p) is ".fsproj" or ".csproj").ToArray() : solutions;
            if (choices.Length != 1)
                throw new InvalidDataException("no unique root project or solution. Use --project <path> or --no-verify.");
            project = Path.GetFileName(choices[0]);
        }
        string path = Path.GetFullPath(project, directory);
        if (!path.StartsWith(directory + Path.DirectorySeparatorChar, StringComparison.Ordinal) || !File.Exists(path)
            || Path.GetExtension(path) is not (".fsproj" or ".csproj" or ".sln" or ".slnx"))
            throw new InvalidDataException("expected a project or solution file in the exported tree");
        foreach (string command in new[] { "build", "test" })
        {
            var info = new ProcessStartInfo("dotnet") { WorkingDirectory = directory, UseShellExecute = false };
            info.ArgumentList.Add(command);
            info.ArgumentList.Add(path);
            if (command == "test") info.ArgumentList.Add("--no-build");
            Console.WriteLine($"Running dotnet {command} for {project}");
            using var process = Process.Start(info) ?? throw new IOException("Could not start dotnet.");
            process.WaitForExit();
            if (process.ExitCode != 0) throw new InvalidOperationException($"dotnet {command} failed. No branch created.");
        }
    }
}
