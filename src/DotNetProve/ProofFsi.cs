#if !PROVE_ENGINE_ONLY
using System.ComponentModel;
using System.Diagnostics;

static class ProofFsi
{
    public const string Usage = "dotnet prove fsi [--path | <FSI arguments>]";

    public static int Run(string[] args)
    {
        if (args is ["--help" or "-h"])
        {
            Console.WriteLine(Usage + """

                Start F# Interactive with DotNetProve.Quotations referenced.
                Try: open DotNetProve.Quotations;;
                     prove <@ fun (x: int) -> x + 1 > x @>;;
                Pass --exec file.fsx to run a trusted script.
                --path prints the assembly path for #r in an existing session.
                """);
            return 0;
        }
        string library = Path.Combine(AppContext.BaseDirectory, "DotNetProve.Quotations.dll");
        if (!File.Exists(library))
        {
            Console.Error.WriteLine($"Missing F# quotation library in {AppContext.BaseDirectory}");
            return 2;
        }
        if (args is ["--path"])
        {
            Console.WriteLine(library);
            return 0;
        }
        try
        {
            // Inherit the console and working directory, including for piped input.
            var start = new ProcessStartInfo("dotnet", ["fsi", "--reference:" + library, .. args])
                { UseShellExecute = false };
            using var fsi = Process.Start(start)!;
            fsi.WaitForExit();
            return fsi.ExitCode;
        }
        catch (Exception e) when (e is Win32Exception or IOException)
        {
            Console.Error.WriteLine($"Cannot start dotnet fsi: {e.Message}");
            return 2;
        }
    }
}
#endif
