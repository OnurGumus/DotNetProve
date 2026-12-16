// Compiled only into the temporary CLI for tests/run.sh --usage.
// Keep the normal compiler's erasure of postconditions, while recording
// the Requires expressions reached as the CLI proves the test projects.
#if CONTRACTS_FULL || SELF_PROOF
#error Caller checks and IL proofs must use separate assemblies.
#endif

global using Contract = CallerChecks;
using System.Collections.Concurrent;
using System.Diagnostics;
using System.Runtime.CompilerServices;

static class CallerChecks
{
    // Keep a single record per reached precondition per process. Log failures
    // immediately so even a caller that catches an exception cannot hide one.
    static readonly ConcurrentDictionary<(string File, int Line), byte> Seen = new();
    static readonly string Directory = Environment.GetEnvironmentVariable("DOTNETPROVE_USAGE_DIR")
        ?? throw new InvalidOperationException("Missing caller check output directory");

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static void Requires(bool condition, [CallerArgumentExpression(nameof(condition))] string? expression = null,
        [CallerMemberName] string member = "", [CallerFilePath] string file = "", [CallerLineNumber] int line = 0)
    {
        if (condition && !Seen.TryAdd((file, line), 0)) return;
        string site = $"{Path.GetFileName(file)}:{line} {member} {expression}";
        string path = Path.Combine(Directory, Environment.ProcessId + (condition ? ".hits" : ".fail"));
        lock (Seen)
            File.AppendAllText(path, site + "\n" + (condition ? "" : Environment.StackTrace + "\n"));
        if (!condition) throw new InvalidOperationException("Caller violated " + site);
    }

    [Conditional("CONTRACTS_FULL")]
    public static void Ensures(bool condition) => throw new InvalidOperationException();
    public static T Result<T>() => throw new InvalidOperationException();
}
