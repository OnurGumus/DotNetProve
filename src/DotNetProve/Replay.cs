using System.Diagnostics;
using System.Globalization;
using System.Numerics;
using System.Reflection;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.Loader;
using System.Text.Json;
using System.Text.RegularExpressions;

sealed record ReplayArgument(string[]? Values, int Alias = -1, uint StringId = 0, bool Intern = false, ListValueModel? Tree = null);
sealed record ReplayRequest(string[] Assemblies, Guid ModuleId, int Token, ReplayArgument[] Arguments);

sealed partial class Proof
{
    public readonly List<string> Replays = new();
    (string[] Names, Slot[] Slots, int[] Blocks) _parameters;
    bool _requiresRewriter;

    string Replay(Options options, string problem, string model, bool underInvariant)
    {
        if (_machine != null) return "skipped (state machine history)";
        if (_concurrent != null) return "skipped (concurrent schedule)";
        if (problem == RepeatedScan) return "skipped (repeating loop state)";
        if (underInvariant)
            return "skipped (loop state may be unreachable)";
        if (nativeWidth != IntPtr.Size * 8)
            return "skipped (different native integer width)";
        var md = _code.R.GetMethodDefinition(_self.H);
        if (AnyTaskResult(md.DecodeSignature(new TypeText(_code), null).ReturnType) != null)
            return "skipped (task result)";
        if (!md.Attributes.HasFlag(MethodAttributes.Static) ||
            !(_code.HasAttribute(_self.H, "ProveAttribute") || _code.HasAttribute(_self.H, "ProveFailsAttribute")))
            return "skipped (requires a marked static spec)";
        if (_requiresRewriter || Relies.Count != 0)
            return "skipped (requires runtime contract rewriting)";

        string? expected = problem switch
        {
            "returns false" => "returned false",
            "creates a delegate for an instance method of null" or "List.forall2 reaches different list lengths" => nameof(ArgumentException),
            "copies a string from a null character array"
                or "calls System.Linq.Enumerable::All on null" or "calls System.Linq.Enumerable::Any on null"
                or "calls System.Linq.Enumerable::All with a null predicate"
                or "calls System.Linq.Enumerable::Any with a null predicate"
                or "calls System.Linq.Enumerable::Aggregate on null"
                or "calls System.Linq.Enumerable::Aggregate with a null accumulator"
                or "calls Microsoft.FSharp.Collections.ArrayModule::Fold on null"
                or "calls System.Linq.Enumerable::Sum on null"
                or "calls System.Linq.Enumerable::Sum with a null selector" => nameof(ArgumentNullException),
            "invokes a null Array.fold function" or "invokes a null List.fold function"
                or "calls Microsoft.FSharp.Collections.ListModule::Fold on null" => nameof(NullReferenceException),
            "divides by zero" => nameof(DivideByZeroException),
            "looks up a missing key" or "List.find has no matching element" => nameof(KeyNotFoundException),
            "adds a duplicate dictionary key" => nameof(ArgumentException),
            "uses a null dictionary key" or "passes null to a HashSet operation" => nameof(ArgumentNullException),
            "negative collection capacity" or "indexes an array through IReadOnlyList out of range"
                or "copies a string outside the character array"
                or "indexes an array through IList out of range"
                => nameof(ArgumentOutOfRangeException),
            "divides MinValue by -1" or "overflows (Math.Abs of MinValue)"
                or "overflows (decimal arithmetic)" or "overflows (decimal conversion)"
                or "overflows (checked arithmetic)" or "overflows (checked conversion)" => nameof(OverflowException),
            "reads an array out of range" or "writes an array out of range" => nameof(IndexOutOfRangeException),
            _ when problem.EndsWith(" of null", StringComparison.Ordinal) => nameof(NullReferenceException),
            _ => null
        };
        if (expected is null)
            return "skipped (no corresponding runtime outcome)";

        try
        {
            var id = _code.R.GetGuid(_code.R.GetModuleDefinition().Mvid);
            var request = new ReplayRequest(options.Assemblies.ToArray(), id, MetadataTokens.GetToken(_self.H), ReplayArguments(model));
            return CounterexampleReplay.Run(request, expected, _solver.Budget);
        }
        catch (Unsupported ex) { return $"skipped ({ex.Message})"; }
        // A failed replay must never change the result of the proof.
        catch (Exception ex) { return $"inconclusive ({ex.GetType().Name})"; }
    }

    // Read the get-value response directly. Keep bit patterns (including -0
    // and NaNs) intact and never fill in bytes missing from a partial model.
    ReplayArgument[] ReplayArguments(string model)
    {
        BigInteger Read(string term)
        {
            var match = Regex.Match(model, @"\(" + term + @"\s+(#x[0-9a-fA-F]+|#b[01]+|\(_ bv\d+ \d+\)|\(- \d+\)|\d+|true|false)\)");
            if (!match.Success)
                throw new Unsupported("incomplete input model");
            string value = match.Groups[1].Value;
            return value switch
            {
                "true" => 1,
                "false" => 0,
                _ when value.StartsWith("(- ") => -BigInteger.Parse(value[3..^1], CultureInfo.InvariantCulture),
                _ => Literal(value) ?? BigInteger.Parse(value, CultureInfo.InvariantCulture)
            };
        }

        var (names, slots, blocks) = _parameters;
        var args = new ReplayArgument[names.Length];
        // The runtime canonicalizes empty strings even when constructed
        // from separate buffers. Reject inconsistent identities before replay.
        uint? empty = _literalIds.TryGetValue("", out var literal) ? (uint)Read(literal.Smt) : null;
        void CheckEmpty(uint id)
        {
            if (_stringIdentityTests != 0 && empty != null && empty != id)
                throw new Unsupported("distinct empty string identities");
            empty = id;
        }
        void CheckTree(ListValueModel node)
        {
            if (node is { kind: "String", value.Length: 0, stringId: uint id }) CheckEmpty(id);
            if (node.items != null) foreach (var child in node.items) CheckTree(child);
        }
        for (int i = 0; i < names.Length; i++)
        {
            Slot slot = slots[i];
            string name = Regex.Escape(names[i]);
            if (slot.Kind == 's' && !IsStruct(slot))
            {
                BigInteger n = Read(name);
                args[i] = new([slot.Number == NumberKind.Decimal ? ShowDecimal(n) : n.ToString(CultureInfo.InvariantCulture)]);
                continue;
            }
            if (slot.Kind is 'l' or 'R' && _listExample != null &&
                _listExample.Inputs.TryGetValue("fs_" + names[i][3..], out var tree))
            {
                CheckTree(tree);
                args[i] = new(null, Tree: tree);
                continue;
            }
            bool text = slot.Kind == 't', intern = false;
            uint id = 0;
            if (text)
            {
                id = (uint)Read(name);
                if (id == 0) { args[i] = new(null); continue; }
                intern = _literalIds.Values.Any(lit => Read(Regex.Escape(lit.Smt)) == id);
            }
            else
            {
                int owner = blocks[i] < 0 ? i : Array.IndexOf(blocks, blocks[i]);
                if (owner < i)
                {
                    args[i] = new(null, owner);
                    continue;
                }
                if (_nullInputs.Contains(names[i]) && !Read(name + "_null").IsZero)
                {
                    args[i] = new(null);
                    continue;
                }
                if (slot.Kind != 'S' || slot.Type != "array")
                    throw new Unsupported("unsupported argument type");
            }
            if (!text && ArrayLayout(slot.Elem) != null)
                throw new Unsupported("replay of record array inputs");
            int size = text ? 2 : slot.ElemBytes;
            BigInteger length = Read(text ? $@"\(str_len {name}\)" : name + "_len");
            if (length > (text ? 32 : 16) / size)
                throw new Unsupported("only a prefix of the input is available");
            string fn = text ? "str_byte " + name : name + "_mem";
            var elements = new string[(int)length];
            for (int j = 0; j < elements.Length; j++)
            {
                BigInteger n = 0;
                for (int b = size - 1; b >= 0; b--)
                {
                    int k = j * size + b;
                    n = (n << 8) | Read($@"\({fn} (?:\(_ bv{k} 64\)|#x{k:x16})\)");
                }
                elements[j] = slot.Elem == "Decimal" ? ShowPackedDecimal(n) : n.ToString(CultureInfo.InvariantCulture);
            }
            if (text && elements.Length == 0) CheckEmpty(id);
            args[i] = new(elements, StringId: id, Intern: intern);
        }
        return args;
    }
}

// Only the worker loads executable spec code. A fresh process per witness
// also keeps static fields from leaking between replays.
static class CounterexampleReplay
{
    public static string Run(ReplayRequest request, string expected, CancellationToken budget)
    {
        const string ended = "skipped (the run's --budget ended)";
        if (budget.IsCancellationRequested) return ended;
        if (Environment.ProcessPath is not string exe) return "inconclusive (no executable path)";
        var start = new ProcessStartInfo(exe)
        {
            UseShellExecute = false, RedirectStandardInput = true,
            RedirectStandardOutput = true, RedirectStandardError = true, CreateNoWindow = true
        };
        if (string.Equals(Path.GetFileNameWithoutExtension(exe), "dotnet", StringComparison.OrdinalIgnoreCase))
            start.ArgumentList.Add(typeof(CounterexampleReplay).Assembly.Location);
        start.ArgumentList.Add("--replay-worker");
        using var process = Process.Start(start);
        if (process == null) return "inconclusive (worker failed)";
        async Task<string?> Exchange()
        {
            // A spec or native dependency could write directly to stdout.
            // Drain it, but retain only a bounded worker response.
            var buffer = new char[4096];
            var output = process.StandardOutput.ReadBlockAsync(buffer, 0, buffer.Length);
            var errors = process.StandardError.BaseStream.CopyToAsync(Stream.Null);
            await process.StandardInput.WriteAsync(JsonSerializer.Serialize(request));
            process.StandardInput.Close();
            int count = await output;
            if (count == buffer.Length)
                await process.StandardOutput.BaseStream.CopyToAsync(Stream.Null);
            await Task.WhenAll(process.WaitForExitAsync(), errors);
            return count == buffer.Length ? null : new string(buffer, 0, count);
        }
        try
        {
            string? result = Exchange().WaitAsync(TimeSpan.FromSeconds(5), budget).GetAwaiter().GetResult();
            if (process.ExitCode != 0 || string.IsNullOrEmpty(result))
                return "inconclusive (worker failed)";
            string? observed = JsonSerializer.Deserialize<string>(result);
            if (observed is null)
                return "skipped (unsupported signature)";
            return observed == expected ? $"confirmed ({observed})" : $"mismatch (expected {expected}, observed {observed})";
        }
        catch (TimeoutException) { return "inconclusive (worker timed out)"; }
        // The counterexample itself is still valid.
        catch (OperationCanceledException) when (budget.IsCancellationRequested) { return ended; }
        finally
        {
            if (!process.HasExited)
            {
                process.Kill(entireProcessTree: true);
                process.WaitForExit(1000);
            }
        }
    }

    public static int Worker()
    {
        var output = Console.Out;
        Console.SetOut(TextWriter.Null);
        Console.SetError(TextWriter.Null);
        try
        {
            var request = JsonSerializer.Deserialize<ReplayRequest>(Console.In.ReadToEnd());
            if (request == null) return 1;
            // The tool can reference a different FSharp.Core version
            // from the one beside the spec. Resolve the spec's dependencies
            // in their own context for the lifetime of this worker.
            var context = new AssemblyLoadContext("spec replay");
            context.Resolving += (ctx, name) =>
            {
                foreach (string path in request.Assemblies.Skip(1))
                    if (string.Equals(Path.GetFileNameWithoutExtension(path), name.Name, StringComparison.OrdinalIgnoreCase))
                        return ctx.LoadFromAssemblyPath(path);
                if (name.Name == "FSharp.Core" && FSharpDependency(request.Assemblies[^1]) is { } core)
                    return ctx.LoadFromAssemblyPath(core);
                return null;
            };
            var module = context.LoadFromAssemblyPath(request.Assemblies[^1]).ManifestModule;
            if (module.ModuleVersionId != request.ModuleId)
                return 1;
            if (module.ResolveMethod(request.Token) is not MethodInfo method) return 1;
            output.Write(JsonSerializer.Serialize(Invoke(method, request.Arguments)));
            return 0;
        }
        catch { return 1; }
    }

    // Library builds often keep FSharp.Core in the NuGet cache. Resolve the
    // runtime asset selected by the spec, without loading it into the prover.
    static string? FSharpDependency(string assembly)
    {
        string path = Path.ChangeExtension(assembly, ".deps.json");
        if (!File.Exists(path)) return null;
        using var deps = JsonDocument.Parse(File.ReadAllText(path));
        var root = deps.RootElement;
        var target = root.GetProperty("runtimeTarget").GetProperty("name").GetString()!;
        string cache = Environment.GetEnvironmentVariable("NUGET_PACKAGES") ??
            Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.UserProfile), ".nuget", "packages");
        foreach (var package in root.GetProperty("targets").GetProperty(target).EnumerateObject())
        {
            if (!Regex.IsMatch(package.Name, @"^FSharp\.Core/[0-9][a-zA-Z0-9.-]*$")) continue;
            foreach (var asset in package.Value.GetProperty("runtime").EnumerateObject())
            {
                if (!Regex.IsMatch(asset.Name, @"^lib/net[a-zA-Z0-9.]+/FSharp\.Core\.dll$")) continue;
                string file = Path.Combine(cache, package.Name.ToLowerInvariant(), asset.Name);
                if (File.Exists(file)) return Path.GetFullPath(file);
            }
        }
        return null;
    }

    static string? Invoke(MethodInfo method, ReplayArgument[] inputs)
    {
        if (!method.IsStatic || method.ContainsGenericParameters || method.ReturnType.IsByRefLike)
            return null;
        var parameters = method.GetParameters();
        // One identity space for all arguments, including nested record
        // fields. Equal contents alone neither imply nor exclude aliasing.
        var strings = new Dictionary<uint, string>();
        string Text(uint id, string value, bool intern)
        {
            if (!strings.TryGetValue(id, out var text))
                strings[id] = text = intern ? string.Intern(value) : value;
            return text;
        }
        var args = new object?[inputs.Length];
        for (int i = 0; i < inputs.Length; i++)
        {
            Type type = parameters[i].ParameterType;
            var (values, alias, stringId, intern, tree) = inputs[i];
            if (type.IsByRef || type.IsByRefLike || type.IsPointer)
                return null;
            if (tree != null)
                args[i] = BuildValue(type, tree, Text);
            else if (alias >= 0)
                args[i] = args[alias];
            else if (values is null)
                args[i] = null;
            else if (type == typeof(string) || type.IsSZArray)
            {
                Type? element = type == typeof(string) ? typeof(char) : type.GetElementType();
                if (element == null) return null;
                Array array = Array.CreateInstance(element, values.Length);
                for (int j = 0; j < values.Length; j++)
                {
                    object? value = Scalar(element, values[j]);
                    if (value is null) return null;
                    array.SetValue(value, j);
                }
                if (type == typeof(string))
                {
                    string text = new((char[])array);
                    args[i] = Text(stringId, text, intern);
                }
                else
                    args[i] = array;
            }
            else if ((args[i] = Scalar(type, values.Single())) is null)
                return null;
        }
        try
        {
            return method.Invoke(null, args) switch
            {
                false => "returned false",
                true => "returned true",
                _ => "returned normally"
            };
        }
        catch (TargetInvocationException ex) when (ex.InnerException != null)
        {
            if (ex.InnerException is FileNotFoundException or FileLoadException or TypeLoadException
                or MissingMemberException or BadImageFormatException or DllNotFoundException)
                throw;
            var type = ex.InnerException.GetType();
            return type.Assembly == typeof(Exception).Assembly ? type.Name : $"threw {type.FullName}";
        }
    }

    // Reconstruct only the parameter's declared types. No type is loaded
    // by a name supplied in the model. This runs only in the replay worker.
    static object? BuildValue(Type type, ListValueModel node, Func<uint, string, bool, string> text)
    {
        const BindingFlags instance = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance;
        const BindingFlags factory = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Static;
        if (node.kind == "list" && type.IsGenericType &&
            type.GetGenericTypeDefinition().FullName == "Microsoft.FSharp.Collections.FSharpList`1")
        {
            Type element = type.GetGenericArguments()[0];
            object list = type.GetProperty("Empty", factory)!.GetValue(null)!;
            var cons = type.GetMethod("Cons", factory, [element, type])!;
            foreach (var item in node.items!.Reverse())
                list = cons.Invoke(null, [BuildValue(element, item, text), list])!;
            return list;
        }
        if (node.kind == "record" && type.FullName == node.value.Replace('/', '+'))
        {
            var fields = node.fields!.Select(n => type.GetProperty(n, instance)!).ToArray();
            var ctor = type.GetConstructor(instance, fields.Select(p => p.PropertyType).ToArray())!;
            var parameters = ctor.GetParameters();
            if (!parameters.Select(p => p.Name).SequenceEqual(node.fields!, StringComparer.OrdinalIgnoreCase))
                throw new InvalidDataException("record constructor fields");
            return ctor.Invoke(fields.Select((p, i) => BuildValue(p.PropertyType, node.items![i], text)).ToArray());
        }
        if (node.kind == "case" && node.value[..node.value.LastIndexOf('/')].Replace('/', '+') == type.FullName)
        {
            string name = "New" + node.value[(node.value.LastIndexOf('/') + 1)..];
            var make = type.GetMethod(name, factory, [typeof(decimal)])!;
            return make.Invoke(null, [BuildValue(typeof(decimal), node.items!.Single(), text)]);
        }
        if (type == typeof(string)) return node.kind == "null" ? null : text(node.stringId!.Value, node.StringValue(), node.intern);
        if (type == typeof(bool)) return bool.Parse(node.value);
        if (type == typeof(decimal)) return Scalar(type, node.value);
        BigInteger n = BigInteger.Parse(node.value, CultureInfo.InvariantCulture);
        ulong bits = (ulong)(n & ulong.MaxValue);
        return Scalar(type, bits.ToString(CultureInfo.InvariantCulture)) ?? throw new InvalidDataException("list element");
    }

    static object? Scalar(Type type, string value)
    {
        if (type == typeof(decimal)) return decimal.Parse(value, CultureInfo.InvariantCulture);
        if (type.IsEnum) return Scalar(Enum.GetUnderlyingType(type), value) is { } v ? Enum.ToObject(type, v) : null;
        ulong bits = ulong.Parse(value, CultureInfo.InvariantCulture);
        if (type == typeof(Half)) return BitConverter.UInt16BitsToHalf((ushort)bits);
        if (type == typeof(float)) return BitConverter.UInt32BitsToSingle((uint)bits);
        if (type == typeof(double)) return BitConverter.UInt64BitsToDouble(bits);
        if (type == typeof(bool)) return bits != 0;
        if (type == typeof(char)) return (char)bits;
        if (type == typeof(byte)) return (byte)bits;
        if (type == typeof(sbyte)) return (sbyte)bits;
        if (type == typeof(ushort)) return (ushort)bits;
        if (type == typeof(short)) return (short)bits;
        if (type == typeof(uint)) return (uint)bits;
        if (type == typeof(int)) return (int)bits;
        if (type == typeof(ulong)) return bits;
        if (type == typeof(long)) return (long)bits;
        if (type == typeof(nuint)) return (nuint)bits;
        if (type == typeof(nint)) return (nint)bits;
        return null;
    }
}
