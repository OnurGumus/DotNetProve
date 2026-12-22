namespace global

// check.py loads this into a replay worker to make the worker hang.
type StartupHook() =
    static member Initialize() =
        if System.Array.IndexOf(System.Environment.GetCommandLineArgs(), "--replay-worker") >= 0 then
            System.Threading.Thread.Sleep 60000
