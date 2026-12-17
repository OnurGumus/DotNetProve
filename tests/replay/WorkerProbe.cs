using System;
using System.IO;
using System.Runtime.CompilerServices;
using System.Threading;

// Only executing the assembly should trigger this probe. Keep the method
// under proof identical in the ordinary and failing-worker runs.
static class WorkerProbe
{
#pragma warning disable CA2255 // This test assembly deliberately observes module initialization.
    [ModuleInitializer]
#pragma warning restore CA2255
    internal static void Start()
    {
        string path = Environment.GetEnvironmentVariable("DOTNETPROVE_TEST_WORKER_PID");
        if (string.IsNullOrEmpty(path)) return;
        File.WriteAllText(path, Environment.ProcessId.ToString());
        switch (Path.GetFileName(path))
        {
            case "timeout.pid": Thread.Sleep(TimeSpan.FromSeconds(30)); break;
            case "exit.pid": Environment.Exit(23); break;
            case "mismatch.pid": throw new InvalidOperationException("Test module initialization failed");
        }
    }
}
