// The command line: which assemblies the engine reads, and where z3 is.
//
//   dotnet prove <specs.dll> [options]
//
// The specs assembly is the one whose [Prove] methods and contracts are
// proved. The engine also needs the IL of everything they call: by default
// every assembly beside it that has IL, and the System.Private.CoreLib.dll
// of the runtime the tool runs on.
//
//   --ref <a.dll>      another assembly to read (more than once)
//   --corelib <p.dll>  this CoreLib (zerocore's System.Runtime.dll in zero
//                      mode) instead of the runtime's
//   --no-neighbours    only the specs, --ref and the CoreLib
//   --z3 <path>        the z3 binary (default: $Z3, then z3 on PATH)
//   --only <name>      one spec (and the contracts it relies on)
//   --widths <32,64>   native int widths to prove for (default: this
//                      process's)
//   --timeout <s>      seconds per Z3 question (default 300)
//   --report msbuild   also print each problem as a compiler error,
//                      file(line,col): error PROVE001: ..., from the PDB
//                      (PROVE_REPORT=msbuild does the same)
//   --raw <z3> <a.dll> ... <specs.dll>
//                      zero-csharp's scripts/prove form: exactly these,
//                      the last holds the specs, widths 32,64
//
// PROVE_ONLY, PROVE_WIDTHS, PROVE_TIMEOUT and PROVE_KEEP still work.

using System.Reflection.Metadata;
using System.Reflection.PortableExecutable;

sealed record Options(string Z3, List<string> Assemblies, string Only, int[] Widths, bool Msbuild);

static class Cli
{
    const string Usage = "usage: dotnet prove <specs.dll> [--ref a.dll] [--corelib p.dll] [--no-neighbours] [--z3 path] [--only name] [--widths 32,64] [--timeout s] [--report msbuild]\n"
        + "       dotnet prove --raw <z3> <assembly.dll> ... <specs.dll>";

    static bool s_msbuild;

    public static Options Parse(string[] args)
    {
        string reportEnv = Environment.GetEnvironmentVariable("PROVE_REPORT");
        if (reportEnv is { Length: > 0 } and not ("msbuild" or "text"))
            return Fail($"PROVE_REPORT is msbuild or text, not {reportEnv}");
        s_msbuild = reportEnv == "msbuild";
        string only = Environment.GetEnvironmentVariable("PROVE_ONLY");
        string widthText = Environment.GetEnvironmentVariable("PROVE_WIDTHS");
        if (args.Length > 0 && args[0] == "--raw")
        {
            if (args.Length < 3)
                return Fail(Usage);
            return Make(Z3Path(args[1]), args.Skip(2).ToList(), only, widthText ?? "32,64");
        }

        string specs = null, corelib = null, z3 = null;
        var refs = new List<string>();
        bool neighbours = true;
        try
        {
        for (int i = 0; i < args.Length; i++)
        {
            string a = args[i];
            string Next() => i + 1 < args.Length ? args[++i] : throw new ArgumentException($"{a} needs a value");
            switch (a)
            {
                case "--ref": refs.Add(Next()); break;
                case "--corelib": corelib = Next(); break;
                case "--no-neighbours": neighbours = false; break;
                case "--z3": z3 = Next(); break;
                case "--only": only = Next(); break;
                case "--report":
                    if (Next() is var r && r is not ("msbuild" or "text"))
                        return Fail("--report is msbuild or text");
                    else
                        s_msbuild = r == "msbuild";
                    break;
                case "--widths": widthText = Next(); break;
                case "--timeout":
                    if (Next() is var t && !int.TryParse(t, out _))
                        return Fail("--timeout needs a number of seconds");
                    Environment.SetEnvironmentVariable("PROVE_TIMEOUT", t);
                    break;
                case "-h" or "--help": Console.WriteLine(Usage); return null;
                default:
                    if (a.StartsWith('-') || specs is not null)
                        return Fail($"unexpected argument {a}\n{Usage}");
                    specs = a;
                    break;
            }
        }
        }
        catch (ArgumentException e)
        {
            return Fail(e.Message);
        }
        if (specs is null)
            return Fail(Usage);
        if (!File.Exists(specs))
            return Fail($"no file {specs}");
        specs = Path.GetFullPath(specs);

        z3 ??= Environment.GetEnvironmentVariable("Z3") is { Length: > 0 } fromEnv ? fromEnv : FindOnPath("z3");
        z3 = z3 is null ? null : Z3Path(z3);  // Make reports a missing one

        corelib ??= typeof(object).Assembly.Location;
        var list = new List<string> { Path.GetFullPath(corelib) };
        foreach (string r in refs)
        {
            if (!File.Exists(r))
                return Fail($"no file {r}");
            list.Add(Path.GetFullPath(r));
        }
        if (neighbours)
            foreach (string f in Directory.EnumerateFiles(Path.GetDirectoryName(specs), "*.dll").Order())
                if (f != specs && HasIL(f))
                    list.Add(f);
        // One copy of each: a name given twice would make every method in it
        // ambiguous, and so not followed.
        list = list.Distinct(StringComparer.Ordinal).Where(f => f != specs).ToList();
        list.Add(specs);
        return Make(z3, list, only, widthText ?? (IntPtr.Size * 8).ToString());
    }

    // z3 as given: a path that exists (a bare name too, in the current
    // directory), or a name on PATH; null if neither.
    static string Z3Path(string z3)
        => z3.Contains(Path.DirectorySeparatorChar) || z3.Contains('/') ? (File.Exists(z3) ? z3 : null)
           : File.Exists(z3) ? Path.GetFullPath(z3) : FindOnPath(z3);

    static Options Make(string z3, List<string> assemblies, string only, string widthText)
    {
        if (z3 is null)
            return Fail((s_msbuild ? "prove: error PROVE002: " : "") + "z3 not found: pip install z3-solver, brew install z3 or apt install z3; or pass --z3 / set Z3");
        var widths = new List<int>();
        foreach (string w in widthText.Split(',', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries))
        {
            if (w is not ("16" or "32" or "64"))
                return Fail($"a native int width is 16, 32 or 64, not {w}");
            widths.Add(int.Parse(w));
        }
        if (widths.Count == 0)
            return Fail("no native int width given");
        return new(z3, assemblies, only, widths.ToArray(), s_msbuild);
    }

    // An assembly with code: not a native library, nor a reference
    // assembly (its bodies are throw null) nor a facade of type forwards.
    static bool HasIL(string path)
    {
        try
        {
            using var pe = new PEReader(File.OpenRead(path));
            if (!pe.HasMetadata)
                return false;
            var r = pe.GetMetadataReader();
            if (!r.IsAssembly || r.MethodDefinitions.Count == 0)
                return false;
            foreach (var ca in r.GetAssemblyDefinition().GetCustomAttributes())
            {
                var c = r.GetCustomAttribute(ca).Constructor;
                if (c.Kind == HandleKind.MemberReference
                    && r.GetMemberReference((MemberReferenceHandle)c).Parent is { Kind: HandleKind.TypeReference } t
                    && r.GetString(r.GetTypeReference((TypeReferenceHandle)t).Name) == "ReferenceAssemblyAttribute")
                    return false;
            }
            return true;
        }
        catch (BadImageFormatException)
        {
            return false;
        }
    }

    static string FindOnPath(string name)
    {
        foreach (string dir in (Environment.GetEnvironmentVariable("PATH") ?? "").Split(Path.PathSeparator))
            foreach (string n in OperatingSystem.IsWindows() ? new[] { name + ".exe", name } : new[] { name })
                if (dir.Length > 0 && File.Exists(Path.Combine(dir, n)))
                    return Path.Combine(dir, n);
        return null;
    }

    static Options Fail(string message)
    {
        Console.Error.WriteLine(message);
        return null;
    }
}
