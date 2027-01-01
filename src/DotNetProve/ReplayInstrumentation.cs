using System.Runtime.Loader;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Mono.Cecil.Rocks;

// Called by a private, in-memory copy of the spec in the replay worker.
// A failed guard or a different postcondition must never confirm the target.
public static class ReplayChecks
{
    internal sealed class Failure(string message) : Exception(message);
    // Predicates execute synchronously on return. Preserve aliases and
    // distinguish the snapshots of recursive calls on the same array.
    sealed class Entry
    {
        public readonly Dictionary<Array, Array> Arrays = new(ReferenceEqualityComparer.Instance);
        public object? Result;
    }
    [ThreadStatic] static Stack<Entry>? frames;
    static Entry Current => frames is { Count: > 0 } ? frames.Peek() : throw new Unsupported("missing quantifier context");
    public static void Begin() => (frames ??= new()).Push(new());
    public static void SetResult<T>(T value) => Current.Result = value;
    public static T Result<T>() => (T)Current.Result!;
    public static void Save(Array? array)
    {
        if (array == null) return;
        var frame = Current.Arrays;
        if (!frame.ContainsKey(array)) frame.Add(array, (Array)array.Clone());
    }

    public static Array? Before(Array? array)
    {
        if (array == null) return null;
        if (Current.Arrays.TryGetValue(array, out var saved)) return saved;
        throw new Unsupported("missing entry array for quantified OldValue");
    }

    public static void End() => frames!.Pop();

    public static void Requires(bool holds)
    {
        if (!holds) throw new Failure("Requires failed");
    }

    public static void Ensures(bool holds)
    {
        if (!holds) throw new Failure("Ensures failed");
    }

    public static void OtherEnsures(bool holds)
    {
        if (!holds) throw new Failure("another Ensures failed");
    }

    public static void Store(object? value)
    {
        if (value == null) throw new Failure("stored null");
    }
}

static partial class CounterexampleReplay
{
    const string Contracts = "System.Diagnostics.Contracts.Contract";
    enum PredicateContext { None, Result, Snapshots }

    static (System.Reflection.Module, int) Instrument(AssemblyLoadContext context, ReplayRequest request)
    {
        var plan = request.Plan!;
        string path = request.Assemblies[^1];
        using var resolver = new DefaultAssemblyResolver();
        resolver.AddSearchDirectory(Path.GetDirectoryName(path)!);
        resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
        if (FSharpDependency(path) is string core) resolver.AddSearchDirectory(Path.GetDirectoryName(core)!);
        using var module = ModuleDefinition.ReadModule(path, new ReaderParameters { AssemblyResolver = resolver });
        if (module.Mvid != request.ModuleId || !module.Attributes.HasFlag(ModuleAttributes.ILOnly))
            throw new Unsupported("unsupported replay module");
        MethodDefinition Method(int token) => (MethodDefinition)module.LookupToken(token);
        var entry = Method(request.Token);
        var constructors = request.Arguments.Select(a => a.Writer?.ConstructorToken).OfType<int>()
            .Distinct().ToDictionary(token => token, Method);
        if (plan.Decode is { } decode && (decode.Token != request.Token || !LengthOnlyDecode(entry, decode.Offset)))
            throw new Unsupported("only a prefix of the input is available");
        if (plan.Store is { } store) ObserveStore(Method(store.Token), store.Offset);
        if (plan.Ensures != null && !plan.Contracts.Any(c => c.Token == plan.Ensures.Token))
            throw new Unsupported("missing postcondition");
        var predicates = plan.Contracts.Any(c => c.PredicateSites is { Length: > 0 }) ? PredicateContext.Snapshots
            : plan.Contracts.Any(c => c.PredicateSites != null) ? PredicateContext.Result : PredicateContext.None;
        foreach (var contract in plan.Contracts)
        {
            var method = Method(contract.Token);
            if (contract.PredicateSites is { } sites) RewritePredicate(method, sites);
            else RewriteContracts(method, contract, plan.Ensures?.Token == contract.Token ? plan.Ensures.Offset : null, predicates);
        }

        using var stream = new MemoryStream();
        module.Write(stream);
        // Cecil groups nested closure types with their owners. Follow the
        // definitions resolved before writing, even when their tokens move.
        for (int i = 0; i < request.Arguments.Length; i++)
            if (request.Arguments[i].Writer is { ConstructorToken: int token } writer)
                request.Arguments[i] = request.Arguments[i] with
                    { Writer = writer with { ConstructorToken = constructors[token].MetadataToken.ToInt32() } };
        stream.Position = 0;
        return (context.LoadFromStream(stream).ManifestModule, entry.MetadataToken.ToInt32());
    }

    // Encoding.Unicode always produces ceil(length / 2) characters, including
    // replacement characters. Permit a zero-filled suffix only if no input
    // bytes can be inspected before the exact whole-array decode.
    static bool LengthOnlyDecode(MethodDefinition entry, int offset)
    {
        var instructions = entry.Body.Instructions;
        int i = instructions.TakeWhile(x => x.Offset < offset).Count();
        if (i < 2 || i >= instructions.Count || instructions[i].Offset != offset ||
            instructions[i].OpCode.Code != Code.Callvirt ||
            instructions[i].Operand is not MethodReference { FullName: "System.String System.Text.Encoding::GetString(System.Byte[])" } ||
            instructions[i - 1].OpCode.Code != Code.Ldarg_0 ||
            instructions[i - 2].OpCode.Code != Code.Call ||
            instructions[i - 2].Operand is not MethodReference { FullName: "System.Text.Encoding System.Text.Encoding::get_Unicode()" })
            return false;
        return instructions.Take(i - 2).All(x => x.OpCode.Code switch
        {
            Code.Nop or Code.Ldarg_0 or Code.Box or Code.Ldlen or Code.Conv_I4 or Code.Ldc_I4 or Code.Ldc_I4_0 or Code.Ceq => true,
            Code.Br_S or Code.Brfalse_S or Code.Brtrue_S =>
                x.Operand is Instruction dest && dest.Offset > x.Offset && dest.Offset <= instructions[i - 2].Offset,
            Code.Call => x.Operand is MethodReference { DeclaringType.FullName: Contracts, Name: "Requires" },
            _ => false
        });
    }

    static MethodReference Hook(MethodDefinition method, string name) =>
        method.Module.ImportReference(typeof(ReplayChecks).GetMethod(name)!);

    static GenericInstanceMethod Hook(MethodDefinition method, string name, TypeReference type) =>
        new(Hook(method, name)) { GenericArguments = { type } };

    static void ObserveStore(MethodDefinition method, int offset)
    {
        var body = method.Body;
        var store = body.Instructions.FirstOrDefault(x => x.Offset == offset);
        if (store?.OpCode.Code != Code.Stfld || store.Operand is not FieldReference { FieldType: { IsValueType: false } } field ||
            store.Previous?.OpCode.OpCodeType == OpCodeType.Prefix || body.HasExceptionHandlers)
            throw new Unsupported("unsupported field store");
        body.SimplifyMacros();
        // Preserve incoming branches and check only after stfld succeeded.
        var value = new VariableDefinition(field.FieldType);
        body.Variables.Add(value);
        var il = body.GetILProcessor();
        store.OpCode = OpCodes.Dup;
        store.Operand = null;
        var next = store.Next;
        il.InsertBefore(next, il.Create(OpCodes.Stloc, value));
        il.InsertBefore(next, il.Create(OpCodes.Stfld, field));
        il.InsertBefore(next, il.Create(OpCodes.Ldloc, value));
        il.InsertBefore(next, il.Create(OpCodes.Call, Hook(method, nameof(ReplayChecks.Store))));
    }

    // Optimized F# stores new argument values and jumps back to Requires.
    // Restore the calls recognized by the prover so that each invocation
    // has its own snapshot locals. Keep the stores and their evaluation order.
    static void RestoreTailCalls(MethodDefinition method, int[] jumps)
    {
        var body = method.Body;
        var il = body.GetILProcessor();
        foreach (int offset in jumps)
        {
            var jump = body.Instructions.Single(x => x.Offset == offset);
            if (!method.IsStatic || method.HasGenericParameters || method.DeclaringType.HasGenericParameters ||
                jump.OpCode.Code != Code.Br || jump.Operand != body.Instructions[0])
                throw new Unsupported("unsupported tail call");
            jump.OpCode = OpCodes.Nop;
            jump.Operand = null;
            var at = jump;
            foreach (var parameter in method.Parameters)
            {
                var load = il.Create(OpCodes.Ldarg, parameter);
                il.InsertAfter(at, load);
                at = load;
            }
            var call = il.Create(OpCodes.Call, method);
            il.InsertAfter(at, call);
            il.InsertAfter(call, il.Create(OpCodes.Ret));
        }
    }

    static Unsupported UnsupportedContract() => new("requires runtime contract rewriting");

    // Keep the original delegate and its guards. Only captured array reads
    // in the validated OldValue operand should see a copy from entry.
    static void RewritePredicate(MethodDefinition method, int[] sites)
    {
        var body = method.Body;
        body.SimplifyMacros();
        var il = body.GetILProcessor();
        var old = sites.ToHashSet();
        foreach (var op in body.Instructions.ToArray())
        {
            if (op.Operand is MethodReference { DeclaringType.FullName: Contracts } call)
            {
                if (call.Name is "ForAll" or "Exists") continue;
                if (call is GenericInstanceMethod { Name: "Result", GenericArguments: [var result] })
                {
                    op.Operand = Hook(method, nameof(ReplayChecks.Result), result);
                    continue;
                }
                if (call is not GenericInstanceMethod { Name: "OldValue", GenericArguments: [var type] } ||
                    !old.Contains(op.Offset) || type.IsArray)
                    throw UnsupportedContract();
                op.OpCode = OpCodes.Nop;
                op.Operand = null;
            }
            else if (old.Contains(op.Offset) && op.OpCode.Code == Code.Ldfld &&
                op.Operand is FieldReference { FieldType: ArrayType array })
            {
                var before = il.Create(OpCodes.Call, Hook(method, nameof(ReplayChecks.Before)));
                il.InsertAfter(op, before);
                il.InsertAfter(before, il.Create(OpCodes.Castclass, array));
            }
        }
    }

    static void PreparePredicates(MethodDefinition method, Instruction first, List<Instruction> post,
        VariableDefinition? returned, PredicateContext predicates)
    {
        var il = method.Body.GetILProcessor();
        il.InsertBefore(first, il.Create(OpCodes.Call, Hook(method, nameof(ReplayChecks.Begin))));
        if (predicates == PredicateContext.Snapshots)
            foreach (var parameter in method.Parameters.Where(p => p.ParameterType.IsArray))
            {
                il.InsertBefore(first, il.Create(OpCodes.Ldarg, parameter));
                il.InsertBefore(first, il.Create(OpCodes.Call, Hook(method, nameof(ReplayChecks.Save))));
            }
        if (returned != null)
        {
            post.Insert(0, il.Create(OpCodes.Ldloc, returned));
            post.Insert(1, il.Create(OpCodes.Call, Hook(method, nameof(ReplayChecks.SetResult), method.ReturnType)));
        }
        post.Add(il.Create(OpCodes.Call, Hook(method, nameof(ReplayChecks.End))));
    }

    static List<Instruction> ExtractPostconditions(MethodBody body, Instruction[] clause,
        Dictionary<Instruction, (int From, TypeReference Type)> snapshots, List<Instruction> results)
    {
        var il = body.GetILProcessor();
        var post = new List<Instruction>();
        var replacements = new Dictionary<Instruction, Instruction>();
        foreach (var op in clause)
        {
            if (!snapshots.TryGetValue(op, out var snapshot))
            {
                il.Remove(op);
                post.Add(op);
                continue;
            }
            // Only the operand of OldValue runs here, after Requires and
            // before the body. Keep surrounding expressions for the return.
            int first = post.FindLastIndex(x => x.Offset == snapshot.From);
            if (first < 0) throw UnsupportedContract();
            var original = post[first];
            for (int i = first; i < post.Count; i++)
            {
                if (results.Contains(post[i])) throw UnsupportedContract();
                il.InsertBefore(op, post[i]);
            }
            post.RemoveRange(first, post.Count - first);
            var saved = new VariableDefinition(snapshot.Type);
            body.Variables.Add(saved);
            op.OpCode = OpCodes.Stloc;
            op.Operand = saved;
            var load = il.Create(OpCodes.Ldloc, saved);
            // A surrounding OldValue may start at this same operand.
            load.Offset = snapshot.From;
            replacements.Add(original, load);
            post.Add(load);
        }
        // A conditional may select between two snapshots. Its target moves
        // to the load in the epilogue. Branches *inside* an operand stay at
        // entry, including jumps to the store of the selected value.
        var exits = post.ToHashSet();
        Instruction Redirect(Instruction target)
        {
            while (replacements.TryGetValue(target, out var load)) target = load;
            return exits.Contains(target) ? target : throw UnsupportedContract();
        }
        foreach (var op in post)
        {
            if (op.Operand is Instruction dest) op.Operand = Redirect(dest);
            if (op.Operand is Instruction[] targets) op.Operand = targets.Select(Redirect).ToArray();
        }
        return post;
    }

    static void PreserveArguments(MethodBody body, Instruction[] code, List<Instruction> post)
    {
        var il = body.GetILProcessor();
        // Ensures refers to the arguments as passed. A store to a parameter
        // changes the body's copy, whereas a write through it remains visible.
        foreach (var parameter in code.Where(x => x.OpCode.Code == Code.Starg)
                     .Select(x => (ParameterDefinition)x.Operand).Distinct())
        {
            var reads = post.Where(x => x.OpCode.Code == Code.Ldarg && x.Operand == parameter).ToArray();
            if (reads.Length == 0) continue;
            var original = new VariableDefinition(parameter.ParameterType);
            body.Variables.Add(original);
            var entry = body.Instructions[0];
            il.InsertBefore(entry, il.Create(OpCodes.Ldarg, parameter));
            il.InsertBefore(entry, il.Create(OpCodes.Stloc, original));
            foreach (var read in reads)
            {
                read.OpCode = OpCodes.Ldloc;
                read.Operand = original;
            }
        }
    }

    static void RewriteContracts(MethodDefinition method, ReplayContract contract, int? target, PredicateContext predicates)
    {
        var body = method.Body;
        var code = body.Instructions.ToArray();
        int start = Array.FindIndex(code, x => x.Offset >= contract.ClosureEnd), end = -1;
        bool found = false;
        var results = new List<Instruction>();
        var snapshots = new Dictionary<Instruction, (int From, TypeReference Type)>();
        for (int i = 0; i < code.Length; i++)
        {
            var op = code[i];
            if (op.Operand is not MethodReference { DeclaringType.FullName: Contracts } call) continue;
            if (op.OpCode.Code != Code.Call) throw UnsupportedContract();
            if (call.Name is "ForAll" or "Exists") continue;
            if (call is GenericInstanceMethod { Name: "OldValue", GenericArguments: [var type] } &&
                contract.OldStarts.TryGetValue(op.Offset, out int from))
            {
                snapshots.Add(op, (from, type));
                continue;
            }
            if (call is GenericInstanceMethod { Name: "Result" } result &&
                result.GenericArguments.Single().FullName == method.ReturnType.FullName)
            {
                results.Add(op);
                continue;
            }
            if (call is GenericInstanceMethod || call.Parameters is not [{ ParameterType.MetadataType: MetadataType.Boolean }])
                throw UnsupportedContract();
            if (call.Name == "Requires" && end == -1 && results.Count == 0 && snapshots.Count == 0)
            {
                op.Operand = Hook(method, nameof(ReplayChecks.Requires));
                start = i + 1;
            }
            else if (call.Name == "Ensures")
            {
                bool selected = target == op.Offset;
                found |= selected;
                op.Operand = Hook(method, selected ? nameof(ReplayChecks.Ensures) : nameof(ReplayChecks.OtherEnsures));
                end = i;
            }
            else throw UnsupportedContract();
        }
        if (start == 0 && end < 0 || target != null && !found || snapshots.Count != contract.OldStarts.Count ||
            results.Concat(snapshots.Keys).Any(x => end < 0 || x.Offset > code[end].Offset))
            throw UnsupportedContract();
        if (end < 0) return;

        // Move postconditions to a single epilogue. The proof has already
        // checked the clause boundaries and the captured-argument setup.
        body.SimplifyMacros();
        var clause = code[start..(end + 1)];
        if ((snapshots.Count > 0 || predicates != PredicateContext.None) && contract.TailJumps.Length > 0)
        {
            RestoreTailCalls(method, contract.TailJumps);
            code = body.Instructions.ToArray();
        }
        var members = clause.ToHashSet();
        bool Captured(Instruction read) => read.OpCode.Code == Code.Ldloc && contract.ClosureEnd > 0 &&
            code.Where(x => x.Operand == read.Operand && x.OpCode.Code is Code.Stloc or Code.Ldloca)
                .Select(x => x.Offset).ToArray() is [var at] && at < contract.ClosureEnd;
        if (body.HasExceptionHandlers ||
            clause.Any(x => !Captured(x) && x.OpCode.FlowControl is not (FlowControl.Branch or FlowControl.Cond_Branch) &&
                x.OpCode.Code is not (Code.Nop or Code.Call or Code.Callvirt or Code.Ldarg or Code.Ldftn or Code.Newobj or Code.Box or
                Code.Ldnull or Code.Ldfld or Code.Ldstr or Code.Ldc_I4 or Code.Ldc_I8 or Code.Ceq or
                Code.Ldlen or Code.Ldelem_I or Code.Ldelem_I1 or Code.Ldelem_I2 or Code.Ldelem_I4 or Code.Ldelem_I8 or
                Code.Ldelem_U1 or Code.Ldelem_U2 or Code.Ldelem_U4 or Code.Ldelem_R4 or Code.Ldelem_R8 or
                Code.Ldelem_Ref or Code.Ldelem_Any or Code.Conv_I4 or Code.Conv_I8 or Code.Conv_U4 or Code.Conv_U8 or
                Code.Add or Code.Sub or Code.Mul or Code.Neg or Code.Ldc_R4 or Code.Ldc_R8 or
                Code.Cgt or Code.Cgt_Un or Code.Clt or Code.Clt_Un)) ||
            code.Any(x => x.OpCode.Code == Code.Ldarga ||
                x.Operand is Instruction dest && members.Contains(x) != members.Contains(dest) ||
                x.Operand is Instruction[] targets && targets.Any(t => members.Contains(x) != members.Contains(t))))
            throw UnsupportedContract();
        var il = body.GetILProcessor();
        var post = ExtractPostconditions(body, clause, snapshots, results);
        PreserveArguments(body, code, post);
        var returned = method.ReturnType.MetadataType == MetadataType.Void ? null : new VariableDefinition(method.ReturnType);
        if (returned != null) body.Variables.Add(returned);
        if (predicates != PredicateContext.None &&
            post.Any(x => x.Operand is MethodReference { DeclaringType.FullName: Contracts, Name: "ForAll" or "Exists" }))
            PreparePredicates(method, code[end + 1], post, returned, predicates);
        foreach (var result in results)
        {
            if (returned == null) throw UnsupportedContract();
            result.OpCode = OpCodes.Ldloc;
            result.Operand = returned;
        }
        foreach (var op in code)
        {
            // F# emits tail. before a final call. It now has more work to do.
            if (op.OpCode.Code == Code.Tail) op.OpCode = OpCodes.Nop;
            if (op.OpCode.Code != Code.Ret) continue;
            if (returned == null)
            {
                op.OpCode = OpCodes.Br;
                op.Operand = post[0];
            }
            else
            {
                op.OpCode = OpCodes.Stloc;
                op.Operand = returned;
                il.InsertAfter(op, il.Create(OpCodes.Br, post[0]));
            }
        }
        foreach (var op in post) il.Append(op);
        if (returned != null) il.Emit(OpCodes.Ldloc, returned);
        il.Emit(OpCodes.Ret);
    }
}
