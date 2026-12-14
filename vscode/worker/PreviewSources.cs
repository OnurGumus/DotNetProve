using System.Text.Json;
using Microsoft.Build.Framework;

// Replace only compiler inputs. In particular, keep F# files in declaration
// order and leave project references, linked files and generated items intact.
public sealed class PreviewSources : ITask
{
    public IBuildEngine BuildEngine { get; set; }
    public ITaskHost HostObject { get; set; }
    [Required] public string Manifest { get; set; }
    [Output] public ITaskItem[] Sources { get; set; } = [];
    [Output] public string PathMap { get; set; }

    public bool Execute()
    {
        var files = new Dictionary<string, string>(OperatingSystem.IsWindows()
            ? StringComparer.OrdinalIgnoreCase : StringComparer.Ordinal);
        foreach (var entry in JsonSerializer.Deserialize<Dictionary<string, string>>(File.ReadAllText(Manifest)))
            files[entry.Key] = entry.Value;
        var maps = new HashSet<string>();
        foreach (var source in Sources)
        {
            string original = source.GetMetadata("FullPath");
            if (!files.TryGetValue(original, out string snapshot)) continue;
            source.ItemSpec = snapshot;
            string mapping = Path.GetDirectoryName(snapshot) + "=" + Path.GetDirectoryName(original);
            // The editor also translates PDB paths when a directory cannot
            // be represented by the compiler's comma-separated path map.
            if (!mapping.Contains(',') && mapping.Count(c => c == '=') == 1)
                maps.Add(mapping);
        }
        if (!string.IsNullOrEmpty(PathMap)) maps.Add(PathMap);
        PathMap = string.Join(",", maps);
        return true;
    }
}
