using System.Diagnostics;
using System.Globalization;
using System.Numerics;
using System.Reflection;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.Loader;
using System.Text.Json;
using System.Text.RegularExpressions;

sealed record ReplayWriter(int? ConstructorToken, string? Representative = null);
sealed record ReplaySite(int Token, int Offset);
sealed record ReplayContract(int Token, Dictionary<int, int> OldStarts, int[] TailJumps,
    int ClosureEnd, int[]? PredicateSites = null);
sealed record ReplayPlan(ReplayContract[] Contracts, ReplaySite? Ensures, ReplaySite? Store, ReplaySite? Decode);
sealed record ReplayArgument(string[]? Values, int Alias = -1, uint StringId = 0, bool Intern = false,
    ListValueModel? Tree = null, ReplayWriter? Writer = null, int? DecodeLength = null);
sealed record ReplayRequest(string[] Assemblies, Guid ModuleId, int Token, ReplayArgument[] Arguments, ReplayPlan? Plan);

sealed partial class Proof
{
    public readonly List<string> Replays = new();
    (string[] Names, Slot[] Slots, int[] Blocks) _parameters;
    readonly HashSet<MethodRef> _replayContracts = [];
    readonly Dictionary<MethodRef, HashSet<int>> _predicateSnapshots = [];
    bool _requiresRewriter => _replayContracts.Count != 0;
    Action? _replayWriter;

    void AddReplay(Options options, Obligation failure, string model, bool underInvariant, List<string>? samples)
    {
        int index = Found.Count;
        void Record() => Replays.Add($"replay #{index} {Replay(options, failure, model, underInvariant, samples)}");
        // Don't execute constructors for discarded counterexample trials.
        if (_writerSample != null) _replayWriter += Record;
        else Record();
    }

    string Replay(Options options, Obligation failure, string model, bool underInvariant, List<string>? samples)
    {
        string problem = failure.What;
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
        if (_replayContracts.Any(m => m.M != _code) || _predicateSnapshots.Keys.Any(m => m.M != _code) ||
            Relies.Any(m => !_replayContracts.Contains(m)))
            return "skipped (requires runtime contract rewriting)";

        ReplaySite? site = failure.AtMethod.M == _code
            ? new(MetadataTokens.GetToken(failure.AtMethod.H), failure.AtPc) : null;
        var ensures = problem.StartsWith("breaks its Ensures", StringComparison.Ordinal) ? site : null;
        var store = problem.StartsWith("stores null in ", StringComparison.Ordinal) ? site : null;
        var decode = problem == "makes a string longer than .NET allows" && failure.AtMethod == _self ? site : null;
        string? expected = problem switch
        {
            "returns false" => "returned false",
            _ when ensures != null => "Ensures failed",
            _ when store != null => "stored null",
            _ when decode != null => nameof(OverflowException),
            "creates a delegate for an instance method of null" or "List.forall2 reaches different list lengths" => nameof(ArgumentException),
            "System.Uri::EscapeDataString with null input" or "System.Uri::UnescapeDataString with null input"
                or "System.Text.RegularExpressions.Regex::Replace with null input" => nameof(ArgumentNullException),
            "invalid pattern in Regex.Replace" => nameof(RegexParseException),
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
            "reads outside its memory" when _predicateSnapshots.TryGetValue(failure.AtMethod, out var sites) &&
                sites.Contains(failure.AtPc) && _obligations.Any(o => o.AtMethod == failure.AtMethod &&
                    o.AtPc == failure.AtPc && o.What == "reads an array out of range") => nameof(IndexOutOfRangeException),
            // Keep the operation-specific outcomes above (including delegate
            // construction). Otherwise use the type supplied by the guard.
            _ when failure.RuntimeException is "System.ArgumentException" or "System.ArgumentOutOfRangeException"
                or "System.ArgumentNullException" or "System.InvalidOperationException" or "System.NullReferenceException"
                => failure.RuntimeException["System.".Length..],
            _ when problem.EndsWith(" of null", StringComparison.Ordinal) => nameof(NullReferenceException),
            _ => null
        };
        if (expected is null)
            return "skipped (no corresponding runtime outcome)";

        try
        {
            var id = _code.R.GetGuid(_code.R.GetModuleDefinition().Mvid);
            var arguments = ReplayArguments(model, samples, decode != null);
            if (decode != null && arguments is not [{ DecodeLength: not null }])
                return "skipped (no corresponding runtime outcome)";
            ReplayPlan? plan = _requiresRewriter || store != null || ensures != null || decode != null
                ? new(_replayContracts.Union(_predicateSnapshots.Keys).Select(ReplayClauses).ToArray(), ensures, store, decode)
                : null;
            var request = new ReplayRequest(options.Assemblies.ToArray(), id, MetadataTokens.GetToken(_self.H), arguments, plan);
            return CounterexampleReplay.Run(request, expected, _solver.Budget);
        }
        catch (Unsupported ex) { return $"skipped ({ex.Message})"; }
        // A failed replay must never change the result of the proof.
        catch (Exception ex) { return $"inconclusive ({ex.GetType().Name})"; }
    }

    ReplayContract ReplayClauses(MethodRef method)
    {
        if (_predicateSnapshots.TryGetValue(method, out var sites))
            return new(MetadataTokens.GetToken(method.H), [], [], 0, sites.ToArray());
        // Reuse the proof's stack analysis. Each OldValue call offset names
        // the first instruction that computes its operand at method entry.
        var parts = ContractParts(method);
        if (parts.Problem != null) throw new Unsupported(parts.Problem);
        return new(MetadataTokens.GetToken(method.H),
            parts.After.Where(p => p.OldAt >= 0).ToDictionary(p => p.OldAt, p => p.From),
            _tailJumps.Where(j => j.Item1 == method).Select(j => j.Item2).ToArray(), ClosureSetupEnd(method));
    }

    // Read the get-value response directly. Keep bit patterns (including -0
    // and NaNs) intact. Only a validated length-only decode can omit bytes.
    ReplayArgument[] ReplayArguments(string model, List<string>? samples, bool decode)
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
        bool Interned(uint id) => _literalIds.Values.Any(lit => Read(Regex.Escape(lit.Smt)) == id);
        ListValueModel SampleField(string name, int offset)
        {
            uint id = 0;
            for (int k = offset + StringIdBytes - 1; k >= offset; k--)
                id = (id << 8) | (byte)Read($@"\({name}_mem (?:\(_ bv{k} 64\)|#x{k:x16})\)");
            if (id == 0) return new("null", "");
            for (int j = 0; j < samples!.Count; j++)
                if (Read($"sampleInput{j}") == id)
                    return ListValueModel.Text(samples[j], id, Interned(id));
            throw new Unsupported("incomplete record text");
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
                intern = Interned(id);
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
                if (_writerSample is { } sample && sample.Name == names[i])
                {
                    args[i] = new(null, Writer: new(sample.Ctor == null ? null : MetadataTokens.GetToken(sample.Ctor.H)));
                    continue;
                }
                if (_writerInputs.TryGetValue(names[i], out var writer))
                {
                    var selected = Read(Regex.Escape(writer.Smt));
                    int region = ObjectRegions(writer).FirstOrDefault(k => IdOf(k).K == (ulong)selected, -1);
                    if (region < 0 || !_staticObjects.Contains(region) && _regions[region].Fields?.Type != TextWriterType)
                        throw new Unsupported("writer state is not available");
                    // Type refinement partitions an open writer into its
                    // tested subclasses and the objects outside all of them.
                    // Prove.Assume is a no-op in the worker, so respect that
                    // partition before choosing a concrete representative.
                    string? representative = null;
                    if (!_staticObjects.Contains(region))
                    {
                        if (!_writerAlternatives.Contains((region, "System.IO.StringWriter")))
                            representative = nameof(StringWriter);
                        else if (!_writerAlternatives.Contains((region, "System.IO.StreamWriter")))
                            representative = nameof(StreamWriter);
                        else throw new Unsupported("no compatible TextWriter representative");
                    }
                    args[i] = new(null, Writer: new(null, representative));
                    continue;
                }
                if (samples is { Count: > 0 } && slot.Type is { } type && RecordState(type) &&
                    _objectInputs.FirstOrDefault(o => o.Name == names[i]).Layout is { } layout &&
                    layout.Type == type && layout.Fields.All(f => f.Slot is { Kind: 'z', Bits: 32 }))
                {
                    var fields = layout.Fields.Select(f => SampleField(name, f.Offset)).ToArray();
                    var record = new ListValueModel("record", type, fields, layout.Fields.Select(f => FieldShown(f.Name)).ToArray());
                    CheckTree(record);
                    args[i] = new(null, Tree: record);
                    continue;
                }
                if (slot.Kind != 'S' || slot.Type != "array")
                    throw new Unsupported("unsupported argument type");
            }
            if (!text && ArrayLayout(slot.Elem) != null)
                throw new Unsupported("replay of record array inputs");
            int size = text ? 2 : slot.ElemBytes;
            BigInteger length = Read(text ? $@"\(str_len {name}\)" : name + "_len");
            int? decodeLength = null;
            if (decode && names.Length == 1 && !text && slot.Elem == "Byte" &&
                length > 2 * StorageLimits.MaxStringLength && length <= Array.MaxLength)
            {
                decodeLength = (int)length;
                length = 16;
            }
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
            args[i] = new(elements, StringId: id, Intern: intern, DecodeLength: decodeLength);
        }
        return args;
    }
}

// Only the worker loads executable spec code. A fresh process per witness
// also keeps static fields from leaking between replays.
static partial class CounterexampleReplay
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
            if (observed.StartsWith("skipped (", StringComparison.Ordinal)) return observed;
            var writers = request.Arguments.Select(a => a.Writer?.Representative).OfType<string>().Distinct().ToArray();
            string detail = writers.Length > 0 ? " using " + string.Join(", ", writers)
                : request.Plan?.Decode != null ? " with zero-filled suffix" : "";
            return observed == expected ? $"confirmed ({observed}{detail})" : $"mismatch (expected {expected}, observed {observed}{detail})";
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
            var (module, token) = request.Plan == null
                ? (context.LoadFromAssemblyPath(request.Assemblies[^1]).ManifestModule, request.Token)
                : Instrument(context, request);
            if (module.ModuleVersionId != request.ModuleId)
                return 1;
            if (module.ResolveMethod(token) is not MethodInfo method) return 1;
            output.Write(JsonSerializer.Serialize(Invoke(method, request.Arguments)));
            return 0;
        }
        catch (Unsupported ex)
        {
            output.Write(JsonSerializer.Serialize($"skipped ({ex.Message})"));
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
            var (values, alias, stringId, intern, tree, writer, decodeLength) = inputs[i];
            if (type.IsByRef || type.IsByRefLike || type.IsPointer)
                return null;
            if (tree != null)
                args[i] = BuildValue(type, tree, Text);
            else if (alias >= 0)
                args[i] = args[alias];
            else if (writer != null)
            {
                if (!typeof(TextWriter).IsAssignableFrom(type)) return null;
                if (writer.ConstructorToken is int token)
                {
                    if (method.Module.ResolveMethod(token) is not ConstructorInfo
                        { IsPublic: true, IsStatic: false, DeclaringType: { } owner } ctor ||
                        ctor.Module != method.Module || ctor.GetParameters().Length != 0 ||
                        owner.IsAbstract || owner.ContainsGenericParameters || !type.IsAssignableFrom(owner))
                        return null;
                    args[i] = ctor.Invoke(null);
                }
                else if (type == typeof(TextWriter))
                    args[i] = writer.Representative switch
                    {
                        null => TextWriter.Null,
                        nameof(StringWriter) => new StringWriter(),
                        nameof(StreamWriter) => new StreamWriter(Stream.Null),
                        _ => throw new Unsupported("unknown TextWriter representative")
                    };
                else return null;
            }
            else if (values is null)
                args[i] = null;
            else if (type == typeof(string) || type.IsSZArray)
            {
                Type? element = type == typeof(string) ? typeof(char) : type.GetElementType();
                if (element == null) return null;
                Array array;
                if (decodeLength is int length)
                {
                    if (type != typeof(byte[]) || (ulong)length <= 2 * StorageLimits.MaxStringLength || length > Array.MaxLength)
                        return null;
                    var memory = GC.GetGCMemoryInfo();
                    if (!Environment.Is64BitProcess || memory.TotalAvailableMemoryBytes < (8L << 30) ||
                        memory.MemoryLoadBytes > 0 && memory.HighMemoryLoadThresholdBytes - memory.MemoryLoadBytes < (3L << 30))
                        throw new Unsupported("insufficient memory for a large Unicode decode");
                    array = new byte[length];
                }
                else array = Array.CreateInstance(element, values.Length);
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
            if (ex.InnerException is ReplayChecks.Failure check) return check.Message;
            if (ex.InnerException is Unsupported unsupported) throw unsupported;
            if (ex.InnerException is FileNotFoundException or FileLoadException or TypeLoadException
                or MissingMemberException or BadImageFormatException or DllNotFoundException)
                throw;
            var type = ex.InnerException.GetType();
            // RegexParseException lives outside CoreLib. Match the framework
            // type itself so a user exception with the same name cannot confirm it.
            return type.Assembly == typeof(Exception).Assembly || type == typeof(RegexParseException)
                ? type.Name : $"threw {type.FullName}";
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
