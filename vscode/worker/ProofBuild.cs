using System.Text;
using System.Text.Json;
using Microsoft.Build.Evaluation;
using Microsoft.Build.Execution;
using Microsoft.Build.Framework;
using Microsoft.Build.Logging;

// One private MSBuild process per active project. Keep the SDK and its tasks
// loaded, but never reuse an evaluation or a target result across requests.
public sealed class ProofBuild : ITask
{
    public IBuildEngine BuildEngine { get; set; }
    public ITaskHost HostObject { get; set; }

    record Request(string Id, string Project, Dictionary<string, string> Properties);

    // Roslyn falls back to a local compiler on connection failure, but it
    // would spend another five seconds trying the same pipe on every edit.
    // Remember the failure only for this worker's short lifetime.
    sealed class CompilerMonitor : ILogger
    {
        public bool Unavailable { get; private set; }
        public LoggerVerbosity Verbosity { get; set; } = LoggerVerbosity.Normal;
        public string Parameters { get; set; }
        public void Initialize(IEventSource events) => events.MessageRaised += (_, message) =>
        {
            if (message.Message?.StartsWith("CompilerServer: server failed - cannot connect", StringComparison.Ordinal) == true)
                Unavailable = true;
        };
        public void Shutdown() { }
    }
    readonly CompilerMonitor compiler = new();

    public bool Execute()
    {
        // EOF also closes the worker if the extension host goes away.
        using var input = new StreamReader(Console.OpenStandardInput(), Encoding.UTF8);
        while (input.ReadLine() is string line)
        {
            var request = JsonSerializer.Deserialize<Request>(line);
            if (compiler.Unavailable)
                request.Properties["UseSharedCompilation"] = "false";
            var restore = new Dictionary<string, string>(request.Properties)
            {
                ["MSBuildIsRestoring"] = "True",
                ["EnableDefaultCompileItems"] = "false",
                ["EnableDefaultEmbeddedResourceItems"] = "false",
                ["EnableDefaultNoneItems"] = "false"
            };
            bool ok = Run(request.Project, restore, "Restore")
                && Run(request.Project, request.Properties, "Build");
            // Separate the reply even from a custom task that didn't print a newline.
            Console.WriteLine();
            Console.WriteLine(request.Id + (ok ? " ok" : " failed"));
            Console.Out.Flush();
        }
        return true;
    }

    bool Run(string project, Dictionary<string, string> properties, string target)
    {
        using var projects = new ProjectCollection();
        using var manager = new BuildManager();
        var options = new BuildParameters(projects)
        {
            EnableNodeReuse = false,
            MaxNodeCount = 1,
            Loggers = [new ConsoleLogger(LoggerVerbosity.Quiet), compiler]
        };
        var result = manager.Build(options, new BuildRequestData(project, properties, null, [target], null));
        if (result.Exception != null) throw result.Exception;
        return result.OverallResult == BuildResultCode.Success;
    }
}
