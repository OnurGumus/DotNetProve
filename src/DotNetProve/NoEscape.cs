using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed class PossibleEscape(string message) : Exception(message);

sealed partial class Proof
{
    // A may-analysis of normal control flow. Only a canonical using may
    // unwind, and its entire finally must dispose the matching scope.
    // Expired is distinct from Row even when a loop reopens the same site.
    [Flags]
    enum Lifetime : byte { None = 0, Outer = 1, Row = 2, Expired = 4, Scope = 8, ScopeAddress = 16 }

    sealed record ScopeBlock(int Start, int End, int Slot);
    const string OpenScopeCall = "Arena::OpenObjectScope()Arena/ObjectScope";

    // A helper can safely return a reference to its caller's live row. It
    // cannot publish it, or return a reference to a row it opened itself.
    // Keep calls with different argument lifetimes or allocators separate.
    sealed class ScopeCall(MethodRef method, Lifetime ambient, Lifetime[] arguments, ProofCaller? parent)
    {
        public readonly MethodRef Method = method;
        public readonly Lifetime Ambient = ambient;
        public readonly Lifetime[] Arguments = arguments;
        public readonly ProofCaller? Parent = parent;
        public readonly HashSet<ScopeCall> Callers = new();
        public Lifetime Returns;
    }

    sealed class ScopeAnalysis
    {
        readonly Dictionary<MethodRef, List<ScopeCall>> calls = new();
        readonly Queue<ScopeCall> pending = new();
        readonly HashSet<ScopeCall> queued = new();
        public bool Opened;

        void Schedule(ScopeCall call)
        {
            if (queued.Add(call)) pending.Enqueue(call);
        }

        public Lifetime Invoke(MethodRef method, Lifetime ambient, Lifetime[] args, ScopeCall? caller, int pc = 0)
        {
            if (!calls.TryGetValue(method, out var contexts))
                calls[method] = contexts = new();
            var call = contexts.Find(c => c.Ambient == ambient && args.AsSpan().SequenceEqual(c.Arguments));
            if (call == null)
            {
                if (contexts.Count >= 256)
                    throw new Unsupported("[NoEscape] too many lifetime combinations for " + Short(method.Key));
                contexts.Add(call = new(method, ambient, args, caller == null ? null : new ProofCaller(caller.Method, pc, caller.Parent)));
                Schedule(call);
            }
            if (caller != null) call.Callers.Add(caller);
            return call.Returns;
        }

        // No known return initially. Revisit callers whenever a callee
        // gains a possible result. This also handles mutually recursive calls
        // without assuming a recursive edge is safe or growing the CLR stack.
        public void Run(Proof proof)
        {
            while (pending.TryDequeue(out var call))
            {
                queued.Remove(call);
                var result = proof.AnalyzeScopeCall(this, call);
                if ((result & ~call.Returns) == 0) continue;
                call.Returns |= result;
                foreach (var caller in call.Callers) Schedule(caller);
            }
            if (!Opened) throw new Unsupported("[NoEscape] no recognized using (arena.OpenObjectScope())");
            foreach (var call in calls.Values.SelectMany(c => c))
                if (call.Returns == Lifetime.None)
                    throw new Unsupported("[NoEscape] no normal return from " + Short(call.Method.Key));
        }
    }

    void CheckObjectScopes(MethodRef method, MethodDefinition md)
    {
        var analysis = new ScopeAnalysis();
        var sig = md.DecodeSignature(new TypeText(method.M), null);
        int count = sig.ParameterTypes.Length + (sig.Header.IsInstance ? 1 : 0);
        analysis.Invoke(method, Lifetime.Outer, Enumerable.Repeat(Lifetime.Outer, count).ToArray(), null);
        analysis.Run(this);
    }

    // Resolve only a unique executable body. A reference assembly or a
    // same-named type from a different dependency cannot describe its effects.
    bool DirectHelper(Callee callee)
    {
        if (callee.Def is not { } def || ReferenceAssembly(def.M)) return false;
        var m = def.M;
        var md = m.R.GetMethodDefinition(def.H);
        string owner = m.TypeName(md.GetDeclaringType());
        if (owner is "Arena" or "Arena/ObjectScope" || md.RelativeVirtualAddress == 0
            || (md.Attributes & (MethodAttributes.Abstract | MethodAttributes.PinvokeImpl)) != 0
            || (md.ImplAttributes & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.InternalCall)) != 0
            || md.Attributes.HasFlag(MethodAttributes.Static) == callee.HasThis
            || callee.HasThis && IsValueType(m, m.R.GetTypeDefinition(md.GetDeclaringType())))
            return false;
        if (callee.LocalOwner != m && (world.AmbiguousStorage.Contains(owner) || !m.R.IsAssembly
            || callee.ReferencedAssembly != (m.ShimTarget?.Name ?? m.R.GetString(m.R.GetAssemblyDefinition().Name))))
            return false;
        static bool Indirect(string t) => t.EndsWith('&') || t.EndsWith('*') || t is "TypedReference" or "fnptr";
        return callee.Sig.Header.CallingConvention == SignatureCallingConvention.Default
            && !Indirect(callee.Sig.ReturnType) && !callee.Sig.ParameterTypes.Any(Indirect)
            && callee.MethodArgs.Length == 0 && callee.TypeArgs.Length == 0;
    }

    Lifetime AnalyzeScopeCall(ScopeAnalysis analysis, ScopeCall call)
    {
        var method = call.Method;
        var m = method.M;
        var md = m.R.GetMethodDefinition(method.H);
        Lifetime returns = Lifetime.None;
        var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
        var code = Instructions(new Frame { Method = method, Il = body.GetILReader() }, annotated: true) ?? throw new Unsupported("unrecognized control flow");
        int pc = 0;
        string Diagnostic(string reason)
        {
            string text = $"[NoEscape] {reason} at {Short(method.Key)} IL_{pc:x4}";
            for (var parent = call.Parent; parent != null; parent = parent.Parent)
                text += " called from " + Short(parent.Method.Key);
            Found.Add(new(text, method, pc, call.Parent, null));
            return text;
        }

        Unsupported Stop(string reason) => new(Diagnostic(reason));
        PossibleEscape Escape(string reason) => new(Diagnostic(reason));

        // Verify the handler before replacing leave/finally with a single
        // lifetime transition. No catches or user finally code can then
        // observe a temporary on an exceptional path within this method.
        var opens = new Dictionary<int, ScopeBlock>();
        foreach (var region in body.ExceptionRegions)
        {
            pc = region.TryOffset;
            int start = code.FindIndex(i => i.Pc == pc);
            var handler = code.Where(i => i.Pc >= region.HandlerOffset
                && i.Pc < region.HandlerOffset + region.HandlerLength && i.Code != ILOpCode.Nop).ToArray();
            if (region.Kind != ExceptionRegionKind.Finally || start < 2
                || code[start - 2].Call != OpenScopeCall || !code[start - 1].StoresLocal
                || handler is not [{ Code: ILOpCode.Ldloca or ILOpCode.Ldloca_s } receiver,
                    .., { Code: ILOpCode.Endfinally }]
                || receiver.Local != code[start - 1].Local
                || !(handler is [_, { Code: ILOpCode.Call, Call: "Arena/ObjectScope::Dispose()Void" }, _]
                    || handler is [_, { Code: ILOpCode.Constrained } type,
                        { Code: ILOpCode.Callvirt, Call: "System.IDisposable::Dispose()Void" }, _]
                        && m.TypeName(MetadataTokens.EntityHandle(type.Operand)) == "Arena/ObjectScope"))
                throw Stop("requires a using that disposes the same Arena.ObjectScope");
            var block = new ScopeBlock(pc, pc + region.TryLength, receiver.Local);
            if (call.Ambient == Lifetime.Row || opens.Values.Any(b => b.Start < block.End && block.Start < b.End))
                throw Stop("nested object scopes are unsupported");
            opens.Add(code[start - 2].Pc, block);
        }

        var instructions = code.ToDictionary(i => i.Pc);
        int locals = body.LocalSignature.IsNil ? 0 :
            m.R.GetStandaloneSignature(body.LocalSignature).DecodeLocalSignature(new TypeText(m), null).Length;
        var sig = md.DecodeSignature(new TypeText(m), null);
        int slots = locals + call.Arguments.Length;
        // Layout at each program point: locals, arguments, evaluation stack.
        // Merge all incoming lifetimes. Changes can only add bits, including
        // on a back edge, so a loop needs no unrolling bound.
        var states = new Dictionary<int, Lifetime[]>();
        var pending = new Queue<int>();
        void Merge(int target, List<Lifetime> values)
        {
            if (values.Count - slots > body.MaxStack || !instructions.ContainsKey(target))
                throw Stop("invalid stack or branch");
            if (!states.TryGetValue(target, out var old))
                states.Add(target, values.ToArray());
            else
            {
                if (old.Length != values.Count) throw Stop("inconsistent stack heights");
                bool changed = false;
                for (int k = 0; k < old.Length; ++k)
                {
                    var union = old[k] | values[k];
                    if (union == old[k]) continue;
                    old[k] = union;
                    changed = true;
                }
                if (!changed) return;
            }
            pending.Enqueue(target);
        }

        Merge(0, [.. Enumerable.Repeat(Lifetime.Outer, locals), .. call.Arguments]);
        while (pending.TryDequeue(out pc))
        {
            _solver.Budget.ThrowIfCancellationRequested();
            var i = instructions[pc];
            var values = states[pc].ToList();
            var scope = opens.Values.FirstOrDefault(b => pc >= b.Start && pc < b.End);
            var allocation = scope == null ? call.Ambient : Lifetime.Row;
            void Next(int target)
            {
                if (opens.Values.FirstOrDefault(b => target >= b.Start && target < b.End) != scope)
                    throw Stop("unstructured jump across a scope boundary");
                Merge(target, values);
            }
            Lifetime Pop()
            {
                if (values.Count <= slots) throw Stop("empty stack");
                var value = values[^1];
                values.RemoveAt(values.Count - 1);
                return value;
            }
            void Load(int slot)
            {
                if ((values[slot] & Lifetime.Expired) != 0)
                    throw Escape(instructions[i.End].Code == ILOpCode.Ret
                        ? "possible arena escape through the return value"
                        : "possible use after object scope disposal");
                if (slot == scope?.Slot)
                    throw Stop("copying an object scope");
                values.Add(values[slot]);
            }
            void Publish(string destination)
            {
                if ((Pop() & Lifetime.Row) != 0)
                    throw Escape("possible arena escape through " + destination);
            }

            if (i.Argument >= 0) Load(locals + i.Argument);
            else if (i.LoadsLocal) Load(i.Local);
            else if (i.StoresLocal)
            {
                if (i.Local == scope?.Slot) throw Stop("overwriting the active scope");
                values[i.Local] = Pop();
            }
            else switch (i.Code)
            {
                case ILOpCode.Nop: break;
                case ILOpCode.Starg: case ILOpCode.Starg_s:
                    values[locals + i.Operand] = Pop();
                    break;
                case ILOpCode.Ldloca: case ILOpCode.Ldloca_s:
                    if (i.Local == scope?.Slot) values.Add(Lifetime.ScopeAddress);
                    else if (instructions[i.End].Call == OpenScopeCall) values.Add(Lifetime.Outer);
                    else throw Stop("an address of a local");
                    break;
                case ILOpCode.Ldarga: case ILOpCode.Ldarga_s:
                    if (instructions[i.End].Call != OpenScopeCall) throw Stop("an address of an argument");
                    values.Add(Lifetime.Outer);
                    break;
                case ILOpCode.Ldnull: case ILOpCode.Ldstr:
                case >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_r8:
                    values.Add(Lifetime.Outer);
                    break;
                case ILOpCode.Dup:
                    var top = Pop();
                    values.Add(top);
                    values.Add(top);
                    break;
                case ILOpCode.Pop: Pop(); break;
                case ILOpCode.Box:
                    // F# emits box even for an existing reference. Keep its
                    // lifetime on the stack, including a live row reference.
                    string type = m.TypeName(MetadataTokens.EntityHandle(i.Operand));
                    if (!world.AmbiguousStorage.Contains(type) && BoxPreservesReference(type))
                        break;
                    goto case ILOpCode.Newarr;
                case ILOpCode.Newarr:
                    Pop();
                    values.Add(allocation);
                    break;
                case ILOpCode.Newobj when i.Call is "System.String::.ctor(Char,Int32)Void" or "System.Object::.ctor()Void":
                    if (i.Call == "System.String::.ctor(Char,Int32)Void") { Pop(); Pop(); }
                    values.Add(allocation);
                    break;
                case ILOpCode.Stfld:
                    Publish("an instance field");
                    Pop();
                    break;
                case ILOpCode.Stsfld:
                    Publish("a static field");
                    break;
                case ILOpCode.Stelem_ref: case ILOpCode.Stelem:
                    Publish("an array element");
                    Pop(); Pop();
                    break;
                case ILOpCode.Ldlen:
                    Pop();
                    values.Add(Lifetime.Outer);
                    break;
                case ILOpCode.Add: case ILOpCode.Sub: case ILOpCode.Mul:
                case >= ILOpCode.Ceq and <= ILOpCode.Clt_un:
                    Pop(); Pop();
                    values.Add(Lifetime.Outer);
                    break;
                case ILOpCode.Call: case ILOpCode.Callvirt:
                    // Trusted ZeroCSharp signatures. In particular GetString
                    // materializes a row value and WriteLine consumes it
                    // synchronously. See docs/specs.md for model assumptions.
                    switch (i.Call)
                    {
                        case OpenScopeCall:
                            if (scope != null || !opens.TryGetValue(pc, out var opened))
                                throw Stop("an unmatched OpenObjectScope");
                            analysis.Opened = true;
                            Pop();
                            if (values.Count != slots) throw Stop("nonempty stack at scope entry");
                            values[opened.Slot] = Lifetime.Scope;
                            Merge(opened.Start, values);
                            continue;
                        case "Arena/ObjectScope::CopyOut(String)String":
                            Pop();
                            if (scope == null || Pop() != Lifetime.ScopeAddress)
                                throw Stop("CopyOut requires the active scope");
                            values.Add(Lifetime.Outer);
                            break;
                        case "System.Data.Common.DbDataReader::GetString(Int32)String":
                        case "Microsoft.Data.Sqlite.SqliteDataReader::GetString(Int32)String":
                        case "Npgsql.NpgsqlDataReader::GetString(Int32)String":
                            Pop(); Pop();
                            values.Add(allocation);
                            break;
                        case "System.Data.Common.DbDataReader::Read()Boolean" when allocation == Lifetime.Row:
                            throw Stop("advancing a reader in an active object scope");
                        case "System.Data.Common.DbDataReader::Read()Boolean":
                        case "System.String::get_Length()Int32":
                            Pop();
                            values.Add(Lifetime.Outer);
                            break;
                        case "System.Console::WriteLine(String)Void":
                            Pop();
                            break;
                        case "System.String::Concat(String,String)String":
                            Pop(); Pop();
                            values.Add(allocation);
                            break;
                        default:
                            var callee = world.Resolve(m, MetadataTokens.EntityHandle(i.Operand));
                            if (i.Code == ILOpCode.Callvirt && callee.Def != null && Overridable(callee.Def))
                                throw Stop("open virtual dispatch to " + Short(callee.Key));
                            if (!DirectHelper(callee))
                                throw Stop("unmodelled call to " + Short(callee.Key));
                            int count = callee.Sig.ParameterTypes.Length + (callee.HasThis ? 1 : 0);
                            var args = new Lifetime[count];
                            for (int k = count - 1; k >= 0; k--)
                            {
                                args[k] = Pop();
                                if ((args[k] & (Lifetime.Scope | Lifetime.ScopeAddress)) != 0)
                                    throw Stop("passing the active scope to a helper");
                            }
                            var result = analysis.Invoke(callee.RequireDefinition(), allocation, args, call, pc);
                            if (result == Lifetime.None) continue; // wait for a normal return
                            if (callee.Sig.ReturnType != "Void") values.Add(result);
                            break;
                    }
                    break;
                case ILOpCode.Leave: case ILOpCode.Leave_s:
                    if (scope == null || opens.Values.Any(b => i.Target >= b.Start && i.Target < b.End))
                        throw Stop("unstructured scope exit");
                    values.RemoveRange(slots, values.Count - slots);
                    for (int k = 0; k < slots; k++)
                        if ((values[k] & ~Lifetime.Outer) != 0) values[k] = Lifetime.Expired;
                    Merge(i.Target, values);
                    continue;
                case >= ILOpCode.Br_s and <= ILOpCode.Blt_un:
                    for (int n = StackEffect(i.Code).Pops; n > 0; n--) Pop();
                    Next(i.Target);
                    if (i.Code is ILOpCode.Br or ILOpCode.Br_s) continue;
                    break;
                case ILOpCode.Ret:
                    if (scope != null) throw Stop("return without disposal");
                    var returned = sig.ReturnType == "Void" ? Lifetime.Outer : Pop();
                    if ((returned & Lifetime.Row) != 0 && call.Ambient != Lifetime.Row)
                        throw Escape("possible arena escape through the return value");
                    returns |= returned;
                    continue;
                default: throw Stop("unsupported instruction " + i.Code);
            }
            Next(i.End);
        }
        return returns;
    }
}
