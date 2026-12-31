using System.Diagnostics;
using System.IO.Pipes;
using System.Runtime.InteropServices;
using System.Security.Cryptography;
using System.Text;

sealed class SolverFailure(string message, bool unknown = false) : Exception(message)
{
    public bool Unknown => unknown;
}

// One Z3 process per worker. Reuse the process, never the assertions or
// declarations of another proof. Each script still owns its push/pop scopes.
sealed class Solver(Options options) : IDisposable
{
    readonly string path = options.Z3;
    readonly string memory = $"-memory:{options.SolverMemoryMb}";

    public bool MemoryPressure { get; private set; }

    // A missing peak measurement only disables the scheduling hint. Z3
    // enforces the limit independently of the host process counters.
    void ObserveMemory(Process child)
    {
        if (!options.Mutate || MemoryPressure) return;
        try
        {
            child.Refresh();
            long resident = Math.Max(child.WorkingSet64, child.PeakWorkingSet64);
            MemoryPressure = resident >= options.SolverMemoryMb * 512L * 1024;
        }
        catch (Exception e) when (e is InvalidOperationException or System.ComponentModel.Win32Exception or NotSupportedException) { }
    }

    static bool OutOfMemory(string? response) =>
        response?.Contains("out of memory", StringComparison.OrdinalIgnoreCase) == true;

    SolverFailure MemoryFailure()
    {
        MemoryPressure = true;
        return new SolverFailure($"z3 failed: out of memory (--solver-memory {options.SolverMemoryMb} MB per process)", unknown: true);
    }

    // A solver in the middle of a question does not notice that its parent has
    // gone. Stop every one when this process is told to stop.
    static readonly System.Collections.Concurrent.ConcurrentDictionary<Process, bool> running = new();
    static readonly PosixSignalRegistration[] signals = StopWithProcess();

    static volatile bool stopping;

    static PosixSignalRegistration[] StopWithProcess()
    {
        static void Stop()
        {
            stopping = true;
            foreach (var child in running.Keys)
                try { child.Kill(entireProcessTree: true); }
                catch (Exception e) when (e is InvalidOperationException or AggregateException or System.ComponentModel.Win32Exception) { } // Already gone.
        }
        AppDomain.CurrentDomain.ProcessExit += (_, _) => Stop();
        return [.. new[] { PosixSignal.SIGINT, PosixSignal.SIGTERM, PosixSignal.SIGHUP, PosixSignal.SIGQUIT }
            .Select(signal => PosixSignalRegistration.Create(signal, _ => Stop()))];
    }

    static Process? Start(ProcessStartInfo info)
    {
        GC.KeepAlive(signals);
        // A worker that just lost its solver must not start another one.
        if (stopping) AwaitExit();
        var child = Process.Start(info);
        if (child == null) return null;
        running[child] = true;
        if (stopping)
        {
            child.Kill(entireProcessTree: true);
            AwaitExit();
        }
        return child;
    }

    // The signal normally ends the process at once. It does not if the parent
    // asked to ignore SIGTERM, and there is no solver left to go on with.
    static void AwaitExit()
    {
        Thread.Sleep(TimeSpan.FromSeconds(5));
        Environment.Exit(1);
    }

    readonly bool keep = !string.IsNullOrEmpty(Environment.GetEnvironmentVariable("PROVE_KEEP"));
    bool interactive = Path.GetFileName(options.Z3) is "z3" or "z3.exe";
    Process? process;
    public CheckProfile? Profile { get; set; }
    // One method can issue hundreds of queries, even if each respects the normal Z3 timeout.
    public CancellationToken Budget { get; set; }

    // Exact input only, including the timeout, tactics, hints and model terms.
    // Never cache counterexamples, undecided answers or partial results.
    readonly HashSet<string> proved = new();
    public string? CacheKey(string script) => SolverProtocol.InMemory(keep, interactive)
        ? Convert.ToHexString(SHA256.HashData(Encoding.UTF8.GetBytes(script))) : null;
    public bool Proved(string? key) => key != null && proved.Contains(key);
    public void Remember(string? key)
    {
        if (SolverProtocol.CanRemember(key != null, interactive, proved.Count)) proved.Add(key!);
    }

    // Z3 counts its own steps. Unlike time, the total for a script does not
    // depend on the machine's speed. Only a search with a work limit asks.
    public bool CountWork { get; set; }
    public long Work { get; private set; }
    static readonly System.Text.RegularExpressions.Regex WorkLine = new(@"^\(:rlimit ([0-9]+)\)\s*\z",
        System.Text.RegularExpressions.RegexOptions.Multiline);

    public (string Output, string Errors, bool Clean) Run(string script)
    {
        using var measurement = Profile?.Measure(CheckProfile.Phase.Solver);
        if (!CountWork) return RunBudgeted(script);
        var result = RunBudgeted(script + "\n(get-info :rlimit)\n");
        var count = WorkLine.Match(result.Output);
        if (!count.Success) return result;
        Work += long.Parse(count.Groups[1].Value);
        return result with { Output = result.Output[..count.Index] };
    }

    (string Output, string Errors, bool Clean) RunBudgeted(string script)
    {
        Budget.ThrowIfCancellationRequested();
        try
        {
            var result = RunCore(script);
            // A solver stopped with this process has not answered.
            if (stopping) AwaitExit();
            return result;
        }
        catch (OperationCanceledException) when (Budget.IsCancellationRequested)
        {
            // A partial response must never reach the next method.
            if (process != null)
            {
                process.Kill(entireProcessTree: true);
                process.WaitForExit();
                running.TryRemove(process, out _);
                process.Dispose();
                process = null;
            }
            throw;
        }
    }

    (string Output, string Errors, bool Clean) RunCore(string script)
    {
        if (SolverProtocol.InMemory(keep, interactive))
        {
            try
            {
                if (process == null)
                {
                    process = Start(new ProcessStartInfo(path, ["-in", "-smt2", memory])
                    {
                        RedirectStandardInput = true,
                        RedirectStandardOutput = true,
                        RedirectStandardError = true,
                        StandardInputEncoding = new UTF8Encoding(false)
                    }) ?? throw new IOException($"Could not start interactive solver '{path}'.");
                    // A wrapper may buffer until EOF. Confirm it can stream
                    // responses before sending a potentially large script.
                    process.StandardInput.WriteLine("(echo \"ready\")");
                    process.StandardInput.Flush();
                    string? greeting = process.StandardOutput.ReadLineAsync().WaitAsync(TimeSpan.FromSeconds(5), Budget).GetAwaiter().GetResult();
                    if (OutOfMemory(greeting)) throw MemoryFailure();
                    if (greeting != "ready")
                        throw new IOException("Z3 did not acknowledge interactive mode.");
                    if (!StderrEmpty()) throw new IOException("Could not verify a clean Z3 startup.");
                }
                Task<string> exchange = Exchange(process, script);
                // No other reader may consume stderr. Look for pending bytes
                // after the stdout end marker, and during long writes/reads so a
                // full diagnostic pipe cannot block the worker indefinitely.
                Task[] tasks = [exchange];
                while (Task.WaitAny(tasks, 100, Budget) < 0)
                    if (!StderrEmpty())
                    {
                        process.Kill();
                        break;
                    }
                string output = exchange.GetAwaiter().GetResult();
                if (StderrEmpty())
                {
                    ObserveMemory(process);
                    return (output, "", true);
                }
            }
            catch (SolverFailure)
            {
                ReleaseProcess();
                MemoryPressure = true;
                throw;
            }
            catch (Exception e) when (e is IOException or TimeoutException)
            {
                // Broken pipe or missing delimiter. Discard partial output.
            }
            // A wrapper may not support interactive input, or a reset may
            // have failed. Never let that state influence a later script.
            Dispose();
            interactive = false;
        }
        return RunFile(script);
    }

    // StreamReader events can lag stdout and never deliver an unterminated
    // line. Inspect the pipe itself. Errors and unsupported handles fall back
    // to file mode, where both streams are read through EOF.
    bool StderrEmpty()
    {
        SafeHandle? handle = process!.StandardError.BaseStream switch
        {
            PipeStream pipe => pipe.SafePipeHandle,
            FileStream file => file.SafeFileHandle,
            _ => null
        };
        if (handle == null || handle.IsInvalid) return false;
        if (OperatingSystem.IsWindows())
            return PeekNamedPipe(handle, 0, 0, 0, out uint available, 0) && available == 0;
        if (!OperatingSystem.IsLinux() && !OperatingSystem.IsMacOS()) return false;
        var fd = new PollFd { Descriptor = (int)handle.DangerousGetHandle(), Events = 1 /* POLLIN */ };
        int ready = poll(ref fd, 1, 0);
        GC.KeepAlive(handle);
        return ready == 0;
    }

    [StructLayout(LayoutKind.Sequential)]
    struct PollFd
    {
        public int Descriptor;
        public short Events, Returned;
    }

    [DllImport("libc")]
    static extern int poll(ref PollFd fds, nuint count, int timeout);

    [DllImport("kernel32.dll")]
    static extern bool PeekNamedPipe(SafeHandle pipe, nint buffer, uint length, nint read, out uint available, nint left);

    // A cancelled writer may still be unwinding when the next process starts.
    // Pin every read and write to the process that began this exchange.
    async Task<string> Exchange(Process process, string script)
    {
        // Drain output during the write. Large models can fill stdout
        // while Z3 is still reading the remaining questions from stdin.
        const string end = "DOTNETPROVE_END";
        var reading = ReadResponse(process.StandardOutput, end);
        await process.StandardInput.WriteAsync(script);
        await process.StandardInput.WriteLineAsync($"(reset)\n(echo \"{end}\")");
        await process.StandardInput.FlushAsync();
        return await reading;
    }

    async Task<string> ReadResponse(StreamReader reader, string end)
    {
        var output = new StringBuilder();
        bool failed = false, exhausted = false;
        while (await reader.ReadLineAsync() is string line)
        {
            if (line == end)
            {
                if (exhausted) throw MemoryFailure();
                if (failed) throw new IOException("Z3 rejected the script or reset.");
                return output.ToString();
            }
            if (IsError(line))
            {
                // Keep draining until the writer has sent the whole batch.
                exhausted |= OutOfMemory(line);
                failed = true;
            }
            if (!failed) output.AppendLine(line);
        }
        if (exhausted) throw MemoryFailure();
        throw new EndOfStreamException("Z3 stopped before completing the script.");
    }

    // A get-value following unsat has no model by design.
    static readonly System.Text.RegularExpressions.Regex MissingModel =
        new(@"^\(error ""line [0-9]+ column [0-9]+: model is not available""\)$", System.Text.RegularExpressions.RegexOptions.Multiline);

    static bool IsError(string line, bool insideModel = false)
    {
        line = line.Trim();
        bool error = line.StartsWith("(error", StringComparison.Ordinal);
        return SolverProtocol.ProtocolError(line == "unsupported", error, error && MissingModel.IsMatch(line), insideModel);
    }

    // The solver echoes our IDs in order, including non-contiguous IDs
    // during retries. Never search past an unexpected answer for a usable one.
    public static Dictionary<int, (string Answer, string Model)> ReadBatch(string output, List<int> asked,
        SolverAnswer expected, HashSet<int>? models, out int matching, out string? error)
    {
        var answers = new Dictionary<int, (string, string)>();
        matching = 0;
        error = null;
        var lines = output.Split('\n', StringSplitOptions.TrimEntries | StringSplitOptions.RemoveEmptyEntries);
        int i = 0;
        foreach (int index in asked)
        {
            if (i == lines.Length || lines[i] != $"#{index}" || answers.ContainsKey(index)) break;
            i++;
            if (i == lines.Length) break;
            string answer = lines[i];
            var kind = SolverRules.ParseAnswer(answer);
            if (kind == SolverAnswer.Invalid) break;
            i++;
            string model = "";
            bool requested = models?.Contains(index) == true;
            if (SolverProtocol.MissingModelAllowed(requested, i < lines.Length, kind) && MissingModel.IsMatch(lines[i]))
                i++;
            else if (SolverProtocol.ReadModel(requested, kind, i < lines.Length) && lines[i].StartsWith("((", StringComparison.Ordinal))
            {
                // get-value emits one parenthesized list, possibly over many lines.
                int start = i, depth = 0;
                do
                {
                    string line = lines[i];
                    // A decimal echo starts the next query. Bit-vector literals
                    // beginning with #x or #b are still valid model data.
                    bool echo = line.Length > 1 && line[0] == '#' && char.IsAsciiDigit(line[1]);
                    if (!SolverProtocol.ModelLine(line, IsError(line, insideModel: true), echo)) break;
                    for (int pos = 0; pos < line.Length; pos++)
                    {
                        depth = QueryPlan.ModelStep(depth, line[pos], pos, line.Length);
                        if (depth < 0) break;
                    }
                    i++;
                } while (depth > 0 && i < lines.Length);
                if (depth != 0) break;
                if (kind == SolverAnswer.Sat) model = string.Join(" ", lines, start, i - start) + " ";
            }
            if (SolverProtocol.MissingWitness(requested, kind, model.Length)) break;
            answers.Add(index, (answer, model));
            if (SolverRules.CacheMatch(expected, kind)) matching++;
        }
        if (i < lines.Length) error = "unexpected solver output: " + lines[i];
        return answers;
    }

    // Preserve file-based solvers, wrappers and PROVE_KEEP traces.
    (string Output, string Errors, bool Clean) RunFile(string script)
    {
        string tmp = Path.Combine(Path.GetTempPath(), Path.GetRandomFileName() + ".smt2");
        try
        {
            File.WriteAllText(tmp, script);
            if (keep) Console.Error.WriteLine("smt: " + tmp);
            using var p = Start(new ProcessStartInfo(path, [tmp, memory])
            {
                RedirectStandardOutput = true,
                RedirectStandardError = true
            }) ?? throw new IOException($"Could not start solver '{path}'.");
            var errors = p.StandardError.ReadToEndAsync();
            var output = p.StandardOutput.ReadToEndAsync();
            try { Task.WhenAll(output, errors, p.WaitForExitAsync()).WaitAsync(Budget).GetAwaiter().GetResult(); }
            catch (OperationCanceledException)
            {
                p.Kill(entireProcessTree: true);
                p.WaitForExit();
                throw;
            }
            finally { running.TryRemove(p, out _); }
            if (OutOfMemory(output.Result) || OutOfMemory(errors.Result)) throw MemoryFailure();
            // get-value after unsat sets Z3's exit code to 1.
            bool clean = SolverRules.CleanExit(p.ExitCode, !string.IsNullOrWhiteSpace(errors.Result),
                p.ExitCode == 1 && MissingModel.IsMatch(output.Result.Replace("\r\n", "\n")));
            return (output.Result, errors.Result, clean);
        }
        finally
        {
            if (!keep) File.Delete(tmp);
        }
    }

    public void Dispose() => ReleaseProcess();

    public void ReleaseProcess()
    {
        MemoryPressure = false;
        if (process == null) return;
        using var child = process;
        process = null;
        try { child.StandardInput.Close(); }
        catch (IOException) { } // The solver may already have closed its pipe.
        if (!child.WaitForExit(1000))
        {
            child.Kill(entireProcessTree: true);
            child.WaitForExit();
        }
        running.TryRemove(child, out _);
    }
}
