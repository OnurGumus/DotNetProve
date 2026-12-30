using System.Collections.Immutable;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed class PossibleEscape(string message) : Exception(message);

sealed partial class Proof
{
    // A may-analysis of normal control flow. Only a canonical using may
    // unwind, and its entire finally must dispose the matching scope.
    // Expired is distinct from Row even when a loop reopens the same site.
    sealed record ScopeBlock(int Start, int End, int Slot, bool Temporary);
    const string OpenScopeCall = "Arena::OpenObjectScope()Arena/ObjectScope";
    const string OpenTemporary = "Temporary::Open()Temporary/Scope";

    // Temporary.Open is static. Only the Zero implementation carries the
    // allocator contract. A method with the same name in user code does not.
    bool ScopeCleanup(Module m, Instruction open, Instruction[] handler)
    {
        bool temporary = open.Call == OpenTemporary;
        if (!temporary && open.Call != OpenScopeCall) return false;
        if (temporary && (open.Code != ILOpCode.Call ||
            !ZeroLoanMember(world.Resolve(m, MetadataTokens.EntityHandle(open.Operand)), "BflatLib")))
            return false;
        string type = temporary ? "Temporary/Scope" : "Arena/ObjectScope";
        return handler switch
        {
            [_, { Code: ILOpCode.Call } dispose, _] => dispose.Call == type + "::Dispose()Void"
                && (!temporary || ZeroLoanMember(world.Resolve(m, MetadataTokens.EntityHandle(dispose.Operand)), "BflatLib")),
            [_, { Code: ILOpCode.Constrained } constrained,
                { Code: ILOpCode.Callvirt, Call: "System.IDisposable::Dispose()Void" }, _] =>
                m.TypeName(MetadataTokens.EntityHandle(constrained.Operand)) == type,
            _ => false
        };
    }

    // A helper can safely return a reference to its caller's live row. It
    // cannot publish it, or return a reference to a row it opened itself.
    // Keep calls with different argument lifetimes or allocators separate.
    sealed class ScopeCall(MethodRef method, Lifetime ambient, Lifetime[] arguments, ProofCaller? parent,
        bool builderBody, OwnershipContract contract)
    {
        public readonly MethodRef Method = method;
        public readonly Lifetime Ambient = ambient;
        public readonly bool BuilderBody = builderBody;
        public readonly OwnershipContract Contract = contract;
        public readonly Lifetime[] Arguments = arguments;
        public readonly ProofCaller? Parent = parent;
        public MethodRef? TrustedReceiver;
        public readonly HashSet<ScopeCall> Callers = new();
        public Lifetime Returns;
        public readonly HashSet<ArrayRange> ReturnedRanges = new();
        public bool SliceOnly;
        public bool ReturnsOwnedElements = true;
        public OutsideEffects Effects;
        public ulong Made; // arguments that the framework made for this program alone
        public TableFacts ReturnedTable = TableFacts.Default | TableFacts.ExactSet;
    }

    sealed class ScopeAnalysis(Proof proof, bool requireScope, HashSet<MethodRef> unavailable)
    {
        // Keep dataflow evidence local to this attempt. A receiver retry or
        // stronger inferred loan discards all visits of the abandoned pass.
        public readonly HashSet<int>? Points = proof.EditorPoints == null ? null : [];
        public readonly HashSet<MethodRef> Checked = [];
        public readonly HashSet<MethodRef> Unchecked = [];
        public readonly HashSet<TrustedAssume> Assumptions = [];
        public MethodRef? ActiveReceiver;

        // A trusted call can return even when we cannot read one implementation.
        // Only the trusted edge may bypass that body, never a direct call to it.
        public ScopeCall? Receiver(MethodRef body, bool trusted, Lifetime ambient, Lifetime[] args, ScopeCall caller, int pc)
        {
            if (trusted && unavailable.Contains(body))
            {
                Unchecked.Add(body);
                return null;
            }
            var previous = ActiveReceiver;
            if (trusted) ActiveReceiver = body;
            var result = Invoke(body, ambient, args, caller, pc);
            ActiveReceiver = previous;
            Checked.Add(body);
            return result;
        }

        readonly Dictionary<MethodRef, List<ScopeCall>> calls = new();
        readonly Queue<ScopeCall> pending = new();
        readonly HashSet<ScopeCall> queued = new();
        public bool RequiresScope => requireScope;
        string Marker => requireScope ? "[NoEscape]" : "[Ownership]";
        public bool Opened;
        // Rows were read from a trusted reader, and a value may be of a data
        // reader class of the program's own. Together they are refused, for
        // the reason in OtherReader.
        public bool ReadsRows;
        public string? OtherReader;

        void Schedule(ScopeCall call)
        {
            if (queued.Add(call)) pending.Enqueue(call);
        }

        public ScopeCall Invoke(MethodRef method, Lifetime ambient, Lifetime[] args, ScopeCall? caller, int pc = 0, bool builderBody = false, ulong made = 0)
        {
            var contract = proof.OwnershipOf(method);
            // A generated Invoke is the lexical body of the checked function.
            // Its parameters are the closure and unit, not the caller's inputs.
            if (builderBody && caller?.Contract.Checked == true)
                contract = contract with { Checked = true };
            args = BindArguments(contract, args);
            if (!calls.TryGetValue(method, out var contexts))
                calls[method] = contexts = new();
            var call = contexts.Find(c => c.BuilderBody == builderBody && c.Contract.Checked == contract.Checked
                && c.Ambient == ambient && c.Made == made && args.AsSpan().SequenceEqual(c.Arguments));
            if (call == null)
            {
                if (contexts.Count >= 256)
                    throw new Unsupported(Marker + " too many lifetime combinations for " + Short(method.Key));
                var parent = caller == null ? null : new ProofCaller(caller.Method, pc, caller.Parent);
                contexts.Add(call = new(method, ambient, args, parent, builderBody, contract) { Made = made, TrustedReceiver = ActiveReceiver });
                Schedule(call);
            }
            if (caller != null) call.Callers.Add(caller);
            return call;
        }

        // No known return initially. Revisit callers whenever a callee
        // gains a possible result. This also handles mutually recursive calls
        // without assuming a recursive edge is safe or growing the CLR stack.
        public void Run()
        {
            while (pending.TryDequeue(out var call))
            {
                queued.Remove(call);
                // A later path can add a different interval of an already
                // known array without changing the set of source bits.
                int priorRanges = call.ReturnedRanges.Count;
                var priorTable = call.ReturnedTable;
                bool priorElements = call.ReturnsOwnedElements;
                var priorEffects = call.Effects;
                ActiveReceiver = call.TrustedReceiver;
                var result = proof.AnalyzeScopeCall(this, call);
                ActiveReceiver = null;
                if ((result & ~call.Returns) == 0 && priorRanges == call.ReturnedRanges.Count &&
                    priorTable == call.ReturnedTable && priorElements == call.ReturnsOwnedElements &&
                    priorEffects == call.Effects) continue;
                call.Returns |= result;
                foreach (var caller in call.Callers) Schedule(caller);
            }
            if (requireScope && !Opened) throw new Unsupported("[NoEscape] no recognized arena.OpenObjectScope() or Temporary.Open() scope");
            // A caller may be stalled waiting for a trusted implementation.
            var stalled = calls.Values.SelectMany(c => c).Where(c => c.Returns == Lifetime.None)
                .OrderByDescending(c => c.TrustedReceiver != null).FirstOrDefault();
            if (stalled != null)
            {
                ActiveReceiver = stalled.TrustedReceiver;
                throw new Unsupported(Marker + " no normal return from " + Short(stalled.Method.Key));
            }
        }
    }

    sealed class NeedsMutable(MethodRef helper, Lifetime slots) : Exception
    {
        public readonly MethodRef Helper = helper;
        public readonly Lifetime Slots = slots;
    }

    void CheckObjectScopes(MethodRef method, MethodDefinition md, bool requireScope)
    {
        var sig = md.DecodeSignature(new TypeText(method.M), null);
        if (requireScope && UsesZeroCore() && TaskResult(sig.ReturnType) == "Int32" &&
            !method.M.HasOwnership(method.H) && method.M.HasAttribute(method.H, "NoEscapeAttribute"))
        {
            CheckRequestTask(method);
            return;
        }
        int count = sig.ParameterTypes.Length + (sig.Header.IsInstance ? 1 : 0);
        var arguments = Enumerable.Repeat(Lifetime.Outer, count).ToArray();
        // Start shared. Each retry promotes at least one scoped span, or one
        // reference that an unmarked helper writes through. Discard
        // all summaries because earlier callers (including recursive edges)
        // now need to check exclusivity, overlap and invalidation again.
        var unavailable = new HashSet<MethodRef>();
        while (true)
        {
            var analysis = new ScopeAnalysis(this, requireScope, unavailable);
            int findings = Found.Count;
            bool releaseOpen = ReleaseOpen;
            if (world.ReceiverSlots.TryGetValue(method, out var rule) && rule.Declared)
            {
                if (rule.Problem != null) throw new Unsupported("[Ownership] " + rule.Problem);
                foreach (var body in rule.Bodies)
                {
                    analysis.Checked.Add(body);
                    analysis.Invoke(body, Lifetime.Outer, arguments, null);
                }
            }
            else analysis.Invoke(method, Lifetime.Outer, arguments, null);
            try
            {
                analysis.Run();
                ScopePoints = analysis.Points;
                _receiverAssumptions.UnionWith(analysis.Assumptions);
                CheckedReceivers.UnionWith(analysis.Checked.Select(ReceiverName));
                UncheckedReceivers.UnionWith(analysis.Unchecked.Select(ReceiverName));
                return;
            }
            catch (Unsupported) when (analysis.ActiveReceiver is { } body && unavailable.Add(body))
            {
                // Discard partial summaries and diagnostics, then check the caller
                // and every other implementation again. PossibleEscape still fails.
                Found.RemoveRange(findings, Found.Count - findings);
                ReleaseOpen = releaseOpen;
            }
            catch (NeedsMutable demand)
            {
                var old = _ownership[demand.Helper];
                _ownership[demand.Helper] = old with
                {
                    Mutable = old.Mutable | demand.Slots,
                    Borrowed = old.Borrowed & ~demand.Slots,
                    InferMutable = old.InferMutable & ~demand.Slots
                };
            }
        }
    }

    // Resolve only a unique executable body. A reference assembly or a
    // same-named type from a different dependency cannot describe its effects.
    bool DirectHelper(Callee callee) => callee.MethodArgs.Length == 0 && DirectHelperBody(callee);

    // Only scalar markers have no loans to propagate. The arguments still
    // run through the ownership interpreter, including calls inside clauses.
    bool OwnershipIntrinsic(Callee call)
    {
        if (call.HasThis || call.TypeArgs.Length != 0) return false;
        bool marker = call.MethodArgs.Length == 0 && call.Key is
            ContractType + "Requires(Boolean)Void" or ContractType + "Ensures(Boolean)Void" or
            ContractType + "Assert(Boolean)Void" or ContractType + "EndContractBlock()Void"
            || call.MethodArgs is [var type] && PrimitiveRules.Scalar(type) &&
            call.Key is ContractType + "Result()!!0`1" or ContractType + "OldValue(!!0)!!0`1";
        if (marker && call.ReferencedAssembly == "System.Diagnostics.Contracts")
            return DefinedBy(call, "System.Private.CoreLib") || DefinedBy(call, "System.Diagnostics.Contracts");
        if (!marker && !(call.MethodArgs.Length == 0 && call.Key is
            "System.Math::Min(Int32,Int32)Int32" or "System.Math::Max(Int32,Int32)Int32" or
            "System.Math::Min(Int64,Int64)Int64" or "System.Math::Max(Int64,Int64)Int64"))
            return false;
        RequireFrameworkMember(call);
        return true;
    }

    // Only the lifetime check follows by-reference arguments.
    bool DirectHelperBody(Callee callee, bool allowRefs = false)
    {
        if (callee.Def is not { } def || ReferenceAssembly(def.M)) return false;
        var m = def.M;
        var md = m.R.GetMethodDefinition(def.H);
        string owner = m.TypeName(md.GetDeclaringType());
        if (owner is "Arena" or "Arena/ObjectScope"
            || owner is "Temporary" or "Temporary/Scope" && ZeroLoanMember(callee, "BflatLib")
            || md.RelativeVirtualAddress == 0
            || (md.Attributes & (MethodAttributes.Abstract | MethodAttributes.PinvokeImpl)) != 0
            || (md.ImplAttributes & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.InternalCall)) != 0
            || md.Attributes.HasFlag(MethodAttributes.Static) == callee.HasThis
            || callee.HasThis && IsValueType(m, m.R.GetTypeDefinition(md.GetDeclaringType())))
            return false;
        if (callee.LocalOwner != m && (world.AmbiguousStorage.Contains(owner) || !m.R.IsAssembly
            || callee.ReferencedAssembly != (m.ShimTarget?.Name ?? m.R.GetString(m.R.GetAssemblyDefinition().Name))))
            return false;
        static bool Indirect(string t) => t.EndsWith('&') || t.EndsWith('*') || t is "TypedReference" or "fnptr";
        if (callee.Sig.Header.CallingConvention != SignatureCallingConvention.Default ||
            Indirect(callee.Sig.ReturnType) || callee.TypeArgs.Length != 0) return false;
        for (int k = 0; k < callee.Sig.ParameterTypes.Length; k++)
        {
            var type = callee.Sig.ParameterTypes[k];
            if (Indirect(type) && !(allowRefs && (ScalarRef(type) ||
                type.EndsWith('&') && OwnershipOf(def).TakesSlot(k + (callee.HasThis ? 1 : 0))))) return false;
        }
        return true;
    }

    Lifetime AnalyzeScopeCall(ScopeAnalysis analysis, ScopeCall call)
    {
        var method = call.Method;
        var m = method.M;
        var md = m.R.GetMethodDefinition(method.H);
        var contract = call.Contract;
        bool ownership = contract != default || call.Arguments.Any(a => (a & Origins) != 0);
        Lifetime returns = Lifetime.None;
        var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
        var code = Instructions(new Frame { Method = method, Il = body.GetILReader() }, annotated: true) ?? throw new Unsupported("unrecognized control flow");
        call.SliceOnly = contract.ReturnsSpan && call.Arguments.Length == 1 &&
            (contract.ReturnsLoan || contract.Mutable == 0) && OnlySlicesArgument(code);
        int pc = 0;
        string Diagnostic(string reason)
        {
            string marker = ownership ? "[Ownership]" : "[NoEscape]";
            string text = $"{marker} {reason} at {Short(method.Key)} IL_{pc:x4}";
            for (var parent = call.Parent; parent != null; parent = parent.Parent)
                text += " called from " + Short(parent.Method.Key);
            Found.Add(new(text, method, pc, call.Parent, null));
            return text;
        }

        Unsupported Stop(string reason) => new(Diagnostic(reason));
        // The framework may hand out a fresh object or one it still holds.
        // A complaint about such an operand is a gap in the model.
        bool unknownOperand = false;
        Exception Escape(string reason) => unknownOperand
            ? Stop("cannot establish ownership of a framework result")
            : new PossibleEscape(Diagnostic(reason));

        // Verify the handler before replacing leave/finally with a single
        // lifetime transition. No catches can then observe a temporary on
        // an exceptional path within this method. The Dispose of another
        // using can, so it is also checked where its block starts.
        var opens = new Dictionary<int, ScopeBlock>();
        var cleanups = new List<CleanupBlock>();
        var localTypes = body.LocalSignature.IsNil ? ImmutableArray<string>.Empty :
            m.R.GetStandaloneSignature(body.LocalSignature).DecodeLocalSignature(new TypeText(m), null);
        var structs = new HashSet<string>();
        var sig = md.DecodeSignature(new TypeText(m, structs: structs), null);
        string[] argumentTypes = sig.Header.IsInstance
            ? [DeclaringType(method), .. sig.ParameterTypes] : [.. sig.ParameterTypes];
        void CheckReader(string type, MethodDefinition? user = null)
        {
            bool? own = OwnReader(m, type, structs, user);
            if (own == false) return;
            analysis.OtherReader ??= own == true ? KnownReader : UnknownReader;
            CheckRows(analysis.ReadsRows);
        }
        void CheckRows(bool reads)
        {
            analysis.ReadsRows |= reads;
            if (analysis.ReadsRows && analysis.OtherReader is { } reason) throw Stop(reason);
        }
        // A cast or a framework call can yield a reader of any class.
        void AnyReader(string type)
        {
            if (!Reader(type)) return;
            analysis.OtherReader ??= UnknownReader;
            CheckRows(analysis.ReadsRows);
        }
        foreach (string type in argumentTypes) CheckReader(type, md);
        var collectionLoops = new List<(int Start, int End)>();
        // A method that opens an arena scope keeps the stricter rules. Others
        // can run any finally or catch block, also after an exception.
        bool general = !analysis.RequiresScope && !call.BuilderBody && call.Ambient == Lifetime.Outer &&
            !code.Any(i => i.Call is OpenScopeCall or OpenTemporary);
        if (contract.ReferenceSlots != 0 && !general)
            throw Stop("ref object parameters in an arena scope");
        if (ownership && localTypes.Any(t => t.EndsWith('&') && !ScalarRef(t)))
            throw Stop("ref locals of array or object type");
        var handlers = new List<ExceptionRegion>();
        var outsideSites = new Dictionary<int, int>();
        // The program's own Dispose that a using calls through IDisposable.
        var ownDisposals = new Dictionary<int, MethodRef>();
        foreach (var region in body.ExceptionRegions)
        {
            pc = region.TryOffset;
            int start = code.FindIndex(i => i.Pc == pc);
            var handler = code.Where(i => i.Pc >= region.HandlerOffset
                && i.Pc < region.HandlerOffset + region.HandlerLength && i.Code != ILOpCode.Nop).ToArray();
            if (ownership && region.Kind == ExceptionRegionKind.Finally && CollectionFinally(m, code, start, handler))
            {
                collectionLoops.Add((pc, pc + region.TryLength));
                continue;
            }
            if (general && region.Kind != ExceptionRegionKind.Filter)
            {
                if (region.Kind == ExceptionRegionKind.Finally &&
                    ObjectCleanup(m, code, localTypes, argumentTypes, start, pc + region.TryLength, handler) is { Dispose: { } own } known)
                    ownDisposals.Add(known.Pc, own);
                handlers.Add(region);
                continue;
            }
            if (region.Kind == ExceptionRegionKind.Finally &&
                ObjectCleanup(m, code, localTypes, argumentTypes, start, pc + region.TryLength, handler) is { } cleanup)
            {
                CheckRows(cleanup.Dispose == null);
                cleanups.Add(cleanup);
                continue;
            }
            if (region.Kind != ExceptionRegionKind.Finally || start < 2
                || !code[start - 1].StoresLocal
                || handler is not [{ Code: ILOpCode.Ldloca or ILOpCode.Ldloca_s } receiver,
                    .., { Code: ILOpCode.Endfinally }]
                || receiver.Local != code[start - 1].Local
                || !ScopeCleanup(m, code[start - 2], handler))
                throw Stop((start >= 2 ? code[start - 2].Call : null) switch
                {
                    OpenTemporary => "requires a using that disposes the same Temporary.Scope from Zero's BflatLib",
                    OpenScopeCall => "requires a using that disposes the same Arena.ObjectScope",
                    _ => "unsupported exception handler outside a recognized using or foreach"
                });
            var block = new ScopeBlock(pc, pc + region.TryLength, receiver.Local, code[start - 2].Call == OpenTemporary);
            if (call.Ambient == Lifetime.Row || opens.Values.Any(b => b.Start < block.End && block.Start < b.End))
                throw Stop("nested object scopes are unsupported");
            opens.Add(code[start - 2].Pc, block);
        }
        if (cleanups.Any(b => opens.Values.Any(o => o.Slot == b.Slot || o.Slot == b.Copy)))
            throw Stop("a using that shares a local with an object scope");

        // Reusing a site in a loop can only conflate allocations. A new
        // occurrence never clears moved or expired flags on old aliases.
        var origins = new ScopeOrigins(call.Arguments.Length);
        void RequireWritableSpan(Lifetime value)
        {
            if (contract.InferMutable == 0) return;
            var required = origins.RangeRoots(value) & contract.InferMutable;
            if (required != 0) throw new NeedsMutable(method, required);
        }
        // An unmarked helper, such as a property setter, declares no access.
        // If it writes through a parameter, its callers need exclusive access
        // to that argument. A write that stays shared after that is an error.
        void RequireWritableReference(Lifetime value)
        {
            if (contract.Checked || (value & Lifetime.Shared) == 0) return;
            Lifetime parameters = 0;
            for (int k = 0; k < call.Arguments.Length; k++) parameters |= Origin(k);
            var roots = origins.HasRange(value) ? origins.RangeRoots(value) : value;
            var required = origins.ToRoots(roots) & parameters & ~(contract.Mutable | contract.Spans);
            if (required != 0) throw new NeedsMutable(method, required);
        }
        var loops = IterationWindow.Find(code, handlers);
        IterationWindow? iteration = null;
        Lifetime repeatedSites = 0;
        var fields = ImmutableDictionary<Place, FieldFact>.Empty;
        Lifetime OwnerAtSite(Lifetime source)
        {
            var id = origins.Site(pc);
            if (iteration != null)
                repeatedSites |= id;
            return id | Lifetime.Direct | (source & Lifetime.Row);
        }

        var instructions = code.ToDictionary(i => i.Pc);
        var preceding = code.ToDictionary(i => i.End);
        var targets = code.Where(i => i.Target >= 0).Select(i => i.Target).ToHashSet();
        // An out or ref call can set these at any time, so what a store or a
        // test said about them may no longer hold.
        var addressed = code.Where(i => i.Code is ILOpCode.Ldloca or ILOpCode.Ldloca_s or ILOpCode.Ldarga or ILOpCode.Ldarga_s)
            .Select(i => i.Code is ILOpCode.Ldarga or ILOpCode.Ldarga_s ? localTypes.Length + i.Operand : i.Local).ToHashSet();
        bool SetByAddress(int slot) => addressed.Contains(slot) &&
            PrimitiveRules.Scalar(slot < localTypes.Length ? localTypes[slot] : argumentTypes[slot - localTypes.Length]);
        // The variable whose value the instruction before this one loads.
        int LoadedSlot(int at) => !preceding.TryGetValue(at, out var load) ? -1 : load.LoadsLocal ? load.Local
            : load.Argument >= 0 ? localTypes.Length + load.Argument : -1;
        int? LiteralBefore(int at) => !targets.Contains(at) && preceding.TryGetValue(at, out var load)
            ? RangeConstant(load) : null;
        int locals = localTypes.Length;
        int slots = locals + call.Arguments.Length;
        // Layout at each program point: locals, arguments, evaluation stack.
        // Merge all incoming lifetimes. Changes can only add bits, including
        // on a back edge, so a loop needs no unrolling bound.
        var states = new Dictionary<(int Pc, HandlerRun? Run), ScopeState>();
        HandlerRun? active = null;
        var pending = new Queue<(int Pc, HandlerRun? Run)>();
        void Merge(int target, List<ScopeValue> values) => MergeIn(target, active, values);
        void MergeIn(int target, HandlerRun? within, List<ScopeValue> values)
        {
            var point = (target, within);
            if (values.Count - slots > body.MaxStack || !instructions.ContainsKey(target))
                throw Stop("invalid stack or branch");
            if (!states.TryGetValue(point, out var prior))
            {
                // Each successor gets its own transition. A conditional
                // branch can keep a view live on only one of its edges.
                var incoming = values.ToArray();
                for (int k = 0; k < incoming.Length; k++) incoming[k] = incoming[k].At(target);
                states.Add(point, new ScopeState(incoming, fields));
            }
            else
            {
                var old = prior.Values;
                if (old.Length != values.Count) throw Stop("inconsistent stack heights");
                var joined = JoinFields(prior.Fields, fields);
                bool changed = joined != prior.Fields;
                if (changed) states[point] = prior with { Fields = joined };
                for (int k = 0; k < old.Length; ++k)
                {
                    var union = old[k].Join(values[k].At(target));
                    if (union == old[k]) continue;
                    old[k] = union;
                    changed = true;
                }
                if (!changed) return;
            }
            pending.Enqueue(point);
        }

        // An exception can stop the method here. Run the nearest finally or
        // fault block, or continue in any catch block that might match.
        void Unwind(int from, HandlerRun? within, List<ScopeValue> values)
        {
            foreach (var region in Enclosing(handlers, from))
            {
                var outer = RunAt(within, region.TryOffset);
                var saved = values.GetRange(0, slots);
                if (region.Kind == ExceptionRegionKind.Catch)
                {
                    // The exception object. It can be of any class and hold anything.
                    saved.Add(new ScopeValue(Lifetime.Outer, Outside: new(0, 0, Shared: true, Open: true)));
                    MergeIn(region.HandlerOffset, outer, saved);
                    if (m.TypeName(region.CatchType) is "System.Object" or "System.Exception") return;
                }
                else
                {
                    MergeIn(region.HandlerOffset, new(region, HandlerRun.Unwinding, outer), saved);
                    return;
                }
            }
        }

        // A leave runs each finally block between its try block and target.
        void LeaveTo(int from, int target, HandlerRun? within, List<ScopeValue> values)
        {
            foreach (var region in Enclosing(handlers, from))
                if (region.Kind == ExceptionRegionKind.Finally && !InTry(region, target))
                {
                    MergeIn(region.HandlerOffset, new(region, target, RunAt(within, region.TryOffset)), values);
                    return;
                }
            MergeIn(target, RunAt(within, target), values);
        }

        // A by-value span begins at offset zero in this frame. Rebase
        // returned offsets on the caller's actual range at the call site.
        var entry = new List<ScopeValue>(slots);
        for (int k = 0; k < locals; k++)
            entry.Add(general && body.LocalVariablesInitialized && !SetByAddress(k) ? ScopeValue.NullReference : Lifetime.Outer);
        for (int k = 0; k < call.Arguments.Length; k++)
        {
            string type = contract.TakesSlot(k) ? argumentTypes[k][..^1] : argumentTypes[k];
            bool input = general && type != "String" && !PlainArray(type) && !type.EndsWith('&') && !PrimitiveRules.Scalar(type);
            entry.Add(new ScopeValue(call.Arguments[k],
                ScalarArray: PrimitiveArray(type),
                Outside: new(0, 0, Input: input, Open: input && (k > 63 || (call.Made & 1UL << k) == 0))));
        }
        for (int k = 0; k < call.Arguments.Length; k++)
        {
            if (contract.NeedsOwnedElements(k))
                entry[locals + k] = new(call.Arguments[k], OwnsElements: true);
            if (contract.NeedsDefaultTable(k))
                entry[locals + k] = new(call.Arguments[k], Table: TableFacts.Default);
            if (!contract.TakesSpan(k)) continue;
            var id = origins.Borrow(new ArrayRange(Origin(k), 0, null), out _);
            bool writable = contract.RequiresMutable(k), number = ScalarRef(argumentTypes[k]);
            entry[locals + k] = new(id | (call.Arguments[k] & Lifetime.Row) |
                (writable && !number ? Lifetime.Loan : Lifetime.Shared), Reserved: writable && number,
                Identity: -2 - k);
        }
        var points = EditorPoints?.For(method);
        Merge(0, entry);
        while (pending.TryDequeue(out var next))
        {
            (pc, active) = next;
            unknownOperand = false;
            _solver.Budget.ThrowIfCancellationRequested();
            var i = instructions[pc];
            if (points != null && points.TryGetValue(pc, out int id)) analysis.Points!.Add(id);
            iteration = IterationWindow.At(loops, pc);
            ScopeValue Fresh(Lifetime value) => ownership && (value & (Lifetime.Loan | Lifetime.Shared)) != 0
                ? new(value, iteration) : new(value);
            var values = states[next].Values.ToList();
            fields = states[next].Fields;
            var scope = opens.Values.FirstOrDefault(b => pc >= b.Start && pc < b.End);
            var allocation = scope == null ? call.Ambient : Lifetime.Row;
            bool temporary = scope?.Temporary == true || call.BuilderBody;
            // A call can take an argument and then throw. Return on the shared
            // pool only throws for an array that it did not accept.
            bool unwinds = handlers.Count != 0 && !CannotThrow(i);
            bool unwindsAfter = unwinds && i.Call != PoolReturn && i.Code is ILOpCode.Call or ILOpCode.Callvirt or
                ILOpCode.Newobj or ILOpCode.Ldloca or ILOpCode.Ldloca_s or ILOpCode.Ldarga or ILOpCode.Ldarga_s;
            if (unwinds) Unwind(pc, active, values);
            void Next(int target)
            {
                if (points != null && EditorPoints!.Edge(method.H, pc, target, out int edge)) analysis.Points!.Add(edge);
                if (unwindsAfter) Unwind(pc, active, values);
                if (opens.Values.FirstOrDefault(b => target >= b.Start && target < b.End) != scope)
                    throw Stop("unstructured jump across a scope boundary");
                Merge(target, values);
            }
            static string? ReaderOf(string call, string member) =>
                call.EndsWith(member, StringComparison.Ordinal) ? call[..^member.Length] : null;

            // What the finally of a using does to its object. The code after
            // it runs even if Dispose never returns: a null has no Dispose.
            void Dispose(CleanupBlock block, Lifetime allocator)
            {
                int at = pc;
                pc = block.Pc;
                var held = values[block.Slot];
                CheckLive(held);
                if ((held.Life & Lifetime.Expired) != 0) throw Escape("possible use after object scope disposal");
                if ((held.Life & (Origins | Lifetime.Shared)) != 0 || held.Window != null)
                    throw Stop("a using of a tracked reference");
                if (block.Dispose != null) analysis.Invoke(block.Dispose, allocator, [held.Life], call, pc);
                pc = at;
                if (block.Copy >= 0) values[block.Copy] = held; // what the finally itself writes
            }
            // Only split a field if every path establishes a separate
            // child. Other projections still share the parent's root.
            bool Exact(Lifetime parent) =>
                (parent & (Lifetime.Loan | Lifetime.Shared | Lifetime.Outer | repeatedSites)) == 0 &&
                (parent & Lifetime.Direct) != 0 && OwnershipRules.SingleRoot((ulong)parent);

            bool Independent(Lifetime parent, int token)
            {
                if (!Exact(parent)) return false;
                var fact = fields.GetValueOrDefault(new Place(parent & Origins, token));
                if (origins.LocalContainer(parent)) return fact == FieldFact.Independent;
                int count = FlatBufferCount(m, token);
                return count == 1 || count > 1 && fact == FieldFact.Independent;
            }
            void RequirePresent(Lifetime parent, int? token = null)
            {
                if (fields.Count == 0 || (parent & Origins) == 0) return;
                foreach (var (place, fact) in fields)
                    if ((fact & FieldFact.Missing) != 0 && (place.Root & parent) != 0 &&
                        (token == null || place.Token == token))
                        throw Escape(token == null ? "whole object used with a moved or uninitialized field"
                            : "use of a moved or uninitialized field");
            }
            void Whole(Lifetime value)
            {
                RequirePresent(value);
                if ((value & Lifetime.Direct) != 0) EndLoans(origins.Expand(value));
            }

            void EndLoans(Lifetime roots)
            {
                for (int k = 0; k < values.Count; k++)
                    if ((values[k].Life & Lifetime.Loan) != 0)
                        values[k] = values[k] with { Life = (Lifetime)OwnershipRules.EndLoan(
                            (ulong)values[k].Life, (ulong)roots) };
            }
            void CheckLive(ScopeValue slot)
            {
                if (slot.Window == IterationWindow.Ended)
                    throw Escape("possible use of a borrow after its iteration ended");
                var value = slot.Life;
                if ((value & Lifetime.Moved) != 0) throw Escape("possible use after move");
                if ((value & Lifetime.Invalidated) != 0)
                    throw Escape((value & Lifetime.Loan) != 0 ? "possible use of an ended mutable loan"
                        : "possible use of a borrow after a write or mutable borrow");
                if ((value & Lifetime.Direct) != 0) EndLoans(value);
            }
            // A local, an argument or an operand already on the evaluation
            // stack may name the object. Keep dead borrows harmless until
            // a subsequent instruction actually reads them.
            void Invalidate(Lifetime sources, bool move, bool replace = false)
            {
                if ((sources & Origins) == 0) return;
                for (int k = 0; k < values.Count; k++)
                {
                    // Replacement can consume direct aliases. A shared view
                    // still gets the same stale-view diagnostic as any edit.
                    var alias = values[k].Life;
                    bool consumed = move || replace && (alias & Lifetime.Shared) == 0;
                    values[k] = values[k] with { Life = (Lifetime)OwnershipRules.AfterOwnerUse(
                        (ulong)alias, (ulong)sources, consumed) };
                }
            }
            void EndViews(Lifetime affected)
            {
                // A reference into a child was possibly reached through its parent.
                affected |= origins.InnerViews(affected);
                for (int k = 0; k < values.Count; k++)
                    values[k] = values[k] with { Life = (Lifetime)OwnershipRules.AfterStorageChange(
                        (ulong)values[k].Life, (ulong)affected) };
            }
            void ChangeContents(Lifetime receiver)
            {
                var affected = origins.Expand(receiver);
                if ((receiver & Lifetime.Loan) == 0) EndViews(affected);
                else
                {
                    // The exclusive receiver itself can be used again.
                    Invalidate(affected, move: false);
                    EndLoans(affected & ~(receiver & Origins));
                }
            }
            Lifetime ProjectLoan(Lifetime roots)
            {
                var affected = origins.Expand(roots) | origins.ToRoots(roots);
                // A projection overlaps its parent but not other split fields.
                EndViews(affected);
                return (roots & (Origins | Lifetime.Row)) | Lifetime.Loan;
            }
            Lifetime BorrowRange(Lifetime source, int? start, int? count, bool readOnly, int cursorSite = -1)
            {
                if (!readOnly) RequireWritableSpan(source);
                if (!readOnly && !contract.AllowsExclusive(source, move: false))
                    throw Escape(i.Call == ListStorage ? "mutable list span requires exclusive access"
                        : "mutable array borrow requires exclusive access");
                Lifetime id, conflicts;
                if (origins.IsRange(source))
                    id = origins.Reborrow(source, start, count, cursorSite, out conflicts);
                else
                {
                    if (!OwnershipRules.SingleRoot((ulong)source) ||
                        (source & (Lifetime.Outer | Lifetime.Loan)) != 0 ||
                        (source & Lifetime.Direct) == 0 && (source & contract.Borrowed) == 0)
                        throw Stop(i.Call == ListStorage ? "list span requires a single direct list source"
                            : "array range requires a single direct array source");
                    id = origins.Borrow(new ArrayRange(source & Origins, start, count), out conflicts);
                }
                EndLoans(conflicts);
                if (!readOnly) Invalidate(conflicts, move: false);
                return id | (source & Lifetime.Row) | (readOnly ? Lifetime.Shared : Lifetime.Loan);
            }
            Lifetime Slice(Instruction operation, bool readOnly = false)
            {
                if (!ScalarSpanOperation(m, operation))
                    throw Stop("only primitive array slices are supported");
                int? start = 0, count = null;
                if (operation.Call is ArrayAsSpan or ArraySpanCtor or ArrayReadOnlyCtor or SpanSlice or ReadOnlySlice)
                {
                    count = LiteralBefore(operation.Pc);
                    start = count == null ? null : LiteralBefore(preceding[operation.Pc].Pc);
                    Pop(); Pop();
                }
                else if (operation.Call is ArrayAsSpanTail or SpanTail or ReadOnlyTail)
                {
                    start = LiteralBefore(operation.Pc);
                    Pop();
                }
                readOnly |= operation.Call is ArrayReadOnlyCtor or FullReadOnlyCtor or ArrayToReadOnly or ReadOnlySlice or ReadOnlyTail;
                var source = Pop();
                if (!readOnly && (source & Lifetime.Shared) != 0 && CopySource(instructions, operation.End))
                    readOnly = true;
                return BorrowRange(source, start, count, readOnly);
            }
            void AccessElement(Lifetime array, bool write)
            {
                // A store also pops the value. Only look past a single,
                // straight-line load to recover the literal index.
                int? index = !write ? LiteralBefore(pc) :
                    !targets.Contains(pc) && SimpleLoad(preceding[pc]) ? LiteralBefore(preceding[pc].Pc) : null;
                var affected = index != null && OwnershipRules.SingleRoot((ulong)array)
                    ? origins.Conflicts(new ArrayRange(array & Origins, index, 1)) | array
                    : origins.Expand(array);
                if ((array & Lifetime.Direct) != 0) EndLoans(affected);
                if (write) Write(affected);
            }
            void UseSpan(Lifetime value, bool write)
            {
                // A parent can be resumed after a child loan's last use.
                // A later use of that child must still be diagnosed.
                var children = origins.Descendants(value);
                EndLoans(children);
                if (write) Invalidate(children, move: false);
            }
            Lifetime RangeAddress()
            {
                var address = Pop();
                if (!origins.IsRange(address)) throw Stop("indirect access outside a tracked array range");
                UseSpan(address, write: false);
                return address;
            }
            void WriteIndirect()
            {
                var address = PopValue();
                if (!origins.IsRange(address.Life)) throw Stop("indirect access outside a tracked array range");
                RequireWritableSpan(address.Life);
                UseSpan(address.Life, write: true);
                if (address.Reserved) EndOtherViews(address);
                else Write(address.Life);
            }
            // Taking an address does not say whether it will be written, so
            // it starts as a shared view. The first write, or a call that may
            // write, turns a reserved one into the only valid view. All
            // references to one place share a bit, so many sites need few
            // slots. Their Identity tells a copy from a second address.
            ScopeValue Address(Lifetime source, int? start, int field = 0)
            {
                if ((source & Origins) == 0 || (source & Lifetime.Outer) != 0)
                    throw Stop("the address of a field in an untracked object");
                // An owned child projects an exclusive loan of one root.
                if (!OwnershipRules.SingleRoot((ulong)source) ||
                    (source & Lifetime.Loan) != 0 && !contract.AllowsExclusive(source, move: false))
                    throw Stop("an address requires a single direct source");
                var id = origins.Borrow(new ArrayRange(source & Origins, start, 1, CursorSite: ArrayRange.Reference, Field: field), out _);
                return Fresh(id | (source & Lifetime.Row) | Lifetime.Shared) with
                    { Reserved = contract.AllowsExclusive(source, move: false), Identity = NewIdentity() };
            }
            void EndOtherViews(ScopeValue reference)
            {
                var views = (ulong)origins.SameStorage(reference.Life & Origins);
                for (int k = 0; k < values.Count; k++)
                {
                    if (reference.Identity != -1 && values[k].Identity == reference.Identity) continue;
                    ulong life = OwnershipRules.EndLoan((ulong)values[k].Life, views);
                    values[k] = values[k] with { Life = (Lifetime)OwnershipRules.AfterOwnerUse(life, views, false) };
                }
            }
            void Attach(Lifetime target, Lifetime child, int? token = null, string destination = "an [Owned] field",
                bool sameScope = false)
            {
                Whole(child);
                if (!contract.AllowsExclusive(target, move: false))
                    throw Escape(destination + " requires an exclusive receiver");
                if (!contract.AllowsExclusive(child, move: true))
                    throw Escape(destination + " requires a live owner");
                if (!OwnershipRules.CanAttach((ulong)origins.ToRoots(target), (ulong)child, sameScope))
                    throw Escape((child & Lifetime.Row) != 0 ? "possible arena escape through " + destination
                        : "possible cycle in " + destination);
                Invalidate(origins.Expand(child), move: true);
                if (token is int fieldToken && Exact(target))
                {
                    var place = new Place(target & Origins, fieldToken);
                    // The new owner was disjoint from the complete graph.
                    // Old views through unknown paths still use the root bit.
                    EndViews(target | origins.Existing(place));
                    fields = fields.SetItem(place, FieldFact.Independent);
                }
                else
                {
                    ChangeContents(target);
                }
            }
            void Write(Lifetime target)
            {
                RequireWritableReference(target);
                if ((target & Lifetime.Shared) != 0) throw Escape("write through a shared borrow");
                Invalidate(target, move: false);
            }
            Lifetime Pop() => PopValue().Life;
            ScopeValue PopValue() => PopRaw().Strict;
            // For uses that keep the value as it is, or that a null cannot pass.
            ScopeValue PopRaw()
            {
                if (values.Count <= slots) throw Stop("empty stack");
                var value = values[^1];
                if (value.SlotAddress != null) throw Stop("expected a direct ref argument");
                values.RemoveAt(values.Count - 1);
                unknownOperand |= value.Outside.Known;
                CheckLive(value);
                return value;
            }
            // The address is stable even if another argument changes the variable
            // or moves its old value before the call. Read the contents only at use.
            int PopSlot()
            {
                if (values.Count <= slots || values[^1].SlotAddress is not int slot)
                    throw Stop("expected the address of an array or object variable");
                values.RemoveAt(values.Count - 1);
                return slot;
            }
            void Assign(int slot, ScopeValue stored)
            {
                values[slot] = SetByAddress(slot) ? stored with { Null = false, True = false, Test = 0 } : stored;
                Invalidate(origins.LocalViews(slot), move: false);
                for (int k = 0; k < values.Count; k++)
                    if (Math.Abs(values[k].Test) == slot + 1) values[k] = values[k] with { Test = 0 };
            }
            void Store(int slot) => Assign(slot, PopRaw());
            void Load(int slot)
            {
                CheckLive(values[slot]);
                if ((values[slot].Life & Lifetime.Expired) != 0)
                    throw Escape(instructions[i.End].Code == ILOpCode.Ret
                        ? "possible arena escape through the return value"
                        : "possible use after object scope disposal");
                if (slot == scope?.Slot)
                    throw Stop("copying an object scope");
                values[slot] = Identified(values[slot]);
                values.Add(values[slot]);
            }
            // A new address is named after this instruction. A value that still
            // has the name from an earlier iteration may be another reference.
            int NewIdentity()
            {
                for (int k = 0; k < values.Count; k++)
                    if (values[k].Identity == pc) values[k] = values[k] with { Identity = -1 };
                return pc;
            }
            // Copying a reference renames all its known copies. The names then
            // agree when a join later mixes the reference being copied.
            ScopeValue Identified(ScopeValue value)
            {
                int old = value.Identity;
                if (!value.Reserved || old == pc) return value;
                NewIdentity();
                for (int k = 0; old != -1 && k < values.Count; k++)
                    if (values[k].Identity == old) values[k] = values[k] with { Identity = pc };
                return value with { Identity = pc };
            }
            void LoadSimple(Instruction load)
            {
                if (load.Argument >= 0) Load(locals + load.Argument);
                else if (load.LoadsLocal) Load(load.Local);
                else values.Add(Lifetime.Outer);
            }
            // Whoever can reach the holder can now reach the value. Without a
            // known holder, as for a static field, that is any code.
            void Hold(OutsideObject value, OutsideObject? holder)
            {
                if (!general || value.Plain || !value.Known && !value.External && !value.Open) return;
                if (holder is { } known && (known.Known || known.Input)) Link(value.Join(known));
                else Share(value);
            }
            OutsideObject Publish(string destination)
            {
                var published = PopValue();
                var value = published.Life;
                if ((value & (Origins | Lifetime.Shared)) != 0)
                    throw Escape("possible reference escape through " + destination);
                if ((value & Lifetime.Row) != 0)
                    throw Escape("possible arena escape through " + destination);
                return published.Outside;
            }

            static Lifetime SharedChild(Lifetime parent) =>
                (Lifetime)OwnershipRules.SharedProjection((ulong)parent);

            // A direct test lets the failure branch keep existing views.
            // Snapshot it before applying any successful move or removal.
            int? SplitSuccess(Instruction op, int outputSlot)
            {
                if (instructions[op.End] is not { Code: ILOpCode.Brtrue or ILOpCode.Brtrue_s or
                    ILOpCode.Brfalse or ILOpCode.Brfalse_s } test) return null;
                bool onTrue = test.Code is ILOpCode.Brtrue or ILOpCode.Brtrue_s;
                if (outputSlot >= 0) values[outputSlot] = Lifetime.Outer;
                Next(onTrue ? test.End : test.Target);
                return onTrue ? test.Target : test.End;
            }

            void ApplyPersistentCall()
            {
                var (effect, count, element) = PersistentOperation(m, i);
                Lifetime source = Lifetime.None;
                for (int n = count - 1; n >= 0; n--)
                {
                    var operand = Pop();
                    // The collection becomes a view of each mutable item. A
                    // write could not end the view of an item without a name.
                    if (n == element && ((operand & Origins) == 0 || (operand & Lifetime.Outer) != 0))
                        throw Stop("an F# collection requires a tracked source for a mutable item");
                    Whole(operand);
                    source |= operand;
                }
                if (effect == PersistentEffect.Scalar) { values.Add(Lifetime.Outer); return; }
                if (effect == PersistentEffect.Build) source |= allocation & Lifetime.Row;
                values.Add(Fresh(SharedChild(source)));
            }

            int ApplyQueueStackCall(Instruction op, int outputSlot = -1)
            {
                QueueStackOperation operation;
                try { operation = QueueStackOwnershipOperation(m, op); }
                catch (Unsupported problem) { throw Stop(problem.Message); }
                var effect = operation.Effect;
                bool attempt = op.Call is QueueTryPeek or StackTryPeek or TryDequeue or TryPop;
                if (attempt != (outputSlot >= 0))
                    throw Stop("queue and stack out values require a direct local or argument address");
                var item = !attempt && operation.Arity != 0 ? Pop() : Lifetime.None;
                if (effect == QueueStackEffect.Construct)
                {
                    values.Add(new ScopeValue(OwnerAtSite(allocation), Sequence:
                        allocation == Lifetime.Row ? KnownSequence.LocalRow : KnownSequence.Local, OwnsElements: true));
                    return op.End;
                }
                var receiver = PopValue();
                var container = receiver.Life;
                if ((container & Origins) == 0 || (container & Lifetime.Outer) != 0)
                    throw Stop(operation.Name + " operation without a tracked receiver");
                bool remove = effect == QueueStackEffect.Remove;
                if (remove || effect is QueueStackEffect.Insert or QueueStackEffect.Clear or QueueStackEffect.Resize)
                {
                    if (!contract.AllowsExclusive(container, move: false))
                        throw Escape(operation.Name + " mutation requires exclusive access");
                    if (allocation == Lifetime.Row && receiver.Sequence != KnownSequence.LocalRow &&
                        effect is QueueStackEffect.Insert or QueueStackEffect.Resize && !UsesCollectionHome(m, op))
                        throw Escape("possible arena escape through " + operation.Name + " storage");
                }

                int? success = attempt ? SplitSuccess(op, outputSlot) : null;
                if (effect == QueueStackEffect.Insert && !operation.Scalar && !operation.Text)
                    // LocalRow is a must-fact across merges. The Row bit alone
                    // could mean one branch selected a longer-lived owner.
                    Attach(container, item, destination: "a " + operation.Name + " element store",
                        sameScope: allocation == Lifetime.Row && receiver.Sequence == KnownSequence.LocalRow);
                else if (remove || effect is QueueStackEffect.Insert or QueueStackEffect.Clear or QueueStackEffect.Resize)
                {
                    if (effect == QueueStackEffect.Insert && operation.Text &&
                        (item & (Origins | Lifetime.Shared | Lifetime.Row)) != 0)
                        throw Escape("possible reference escape through a " + operation.Name + " element");
                    ChangeContents(container);
                }
                else Whole(container);

                ScopeValue result = Lifetime.Outer;
                if (effect == QueueStackEffect.Enumerate)
                    result = Fresh(SharedChild(container)) with { Sequence = KnownSequence.Cursor };
                else if (effect == QueueStackEffect.Copy)
                    result = OwnerAtSite(allocation);
                else if (effect == QueueStackEffect.Peek && !operation.Scalar)
                    result = Fresh(SharedChild(container));
                else if (remove && !operation.Scalar)
                {
                    bool independent = receiver.OwnsElements && !operation.Text;
                    var site = independent ? OwnerAtSite(container) : Lifetime.None;
                    result = Fresh((Lifetime)OwnershipRules.RemovedElement((ulong)container, (ulong)site, independent));
                }

                if (attempt)
                {
                    // If the Boolean is lost, default(T) remains possible.
                    values[outputSlot] = success != null ? result : result.Join(Lifetime.Outer);
                    if (success is int target) return target;
                    values.Add(Lifetime.Outer);
                }
                else if (operation.ReportsResult) values.Add(result);
                return op.End;
            }

            int ApplyTableCall(Instruction op, int outputSlot = -1)
            {
                TableOperation operation;
                try { operation = TableOwnershipOperation(m, op); }
                catch (Unsupported problem) { throw Stop(problem.Message); }
                var effect = operation.Effect;
                string name = operation.Set ? "HashSet" : "dictionary";
                bool store = effect == TableEffect.Store;
                bool hasOutput = op.Call is TryGetDictionaryValue or RemoveDictionaryValue or TryGetSetValue;
                if (hasOutput != (outputSlot >= 0))
                    throw Stop(name + " out values require a direct local or argument address");

                // Pop the last operand once. In a set Add it is both the
                // element and key. In a dictionary Add the key precedes it.
                ScopeValue operand = operation.Arity == 0 ? default : PopValue();
                Lifetime item = operand.Life;
                Lifetime key = store && !operation.Set ? Pop() : Lifetime.None;
                bool retainSource = !operation.ScalarValue && !operation.TextValue;
                if (operation.TextValue && (item & Lifetime.Row) != 0 &&
                    effect is TableEffect.Copy or TableEffect.Combine)
                    throw Escape("possible arena escape through a string set");
                if (effect is TableEffect.Copy or TableEffect.Combine or TableEffect.Filter or TableEffect.Compare)
                {
                    if ((operand.Table & TableFacts.ExactSet) == 0)
                        throw Stop("HashSet operations require an exact HashSet source");
                    Whole(item);
                }
                if (effect is TableEffect.Construct or TableEffect.Copy)
                {
                    var owner = OwnerAtSite(allocation);
                    var facts = TableFacts.Default;
                    if (operation.Set) facts |= TableFacts.ExactSet;
                    if (allocation == Lifetime.Row) facts |= TableFacts.LocalRow;
                    if (effect == TableEffect.Copy && retainSource)
                        Attach(owner, item, destination: "a reference set copy");
                    values.Add(new ScopeValue(owner, Table: facts));
                    return op.End;
                }

                var receiver = PopValue();
                var table = receiver.Life;
                if ((table & Origins) == 0 || (table & Lifetime.Outer) != 0)
                    throw Stop(name + " operation without a tracked receiver");
                if ((receiver.Table & TableFacts.Default) == 0 &&
                    effect is not (TableEffect.Count or TableEffect.Clear or TableEffect.Enumerate))
                    throw Stop(name + " key operations require a default constructor or [DefaultComparer]");

                ScopeValue ReadValue() => operation.ScalarValue ? Lifetime.Outer : Fresh(SharedChild(table));
                if (effect is TableEffect.Read or TableEffect.Lookup or TableEffect.Search or TableEffect.Compare or TableEffect.Enumerate)
                {
                    if ((table & Lifetime.Direct) != 0) EndLoans(origins.Expand(table));
                    if (hasOutput) values[outputSlot] = ReadValue();
                    values.Add(effect switch
                    {
                        TableEffect.Read => ReadValue(),
                        TableEffect.Enumerate => Fresh(SharedChild(table)) with { Sequence = KnownSequence.Cursor },
                        _ => Lifetime.Outer
                    });
                    return op.End;
                }
                if (effect == TableEffect.Count) { values.Add(Lifetime.Outer); return op.End; }

                if (!contract.AllowsExclusive(table, move: false))
                    throw Escape(name + " mutation requires exclusive access");
                if (allocation == Lifetime.Row && (receiver.Table & TableFacts.LocalRow) == 0 &&
                    effect is TableEffect.Store or TableEffect.Resize or TableEffect.Combine)
                    throw Escape("possible arena escape through " + name + " storage");

                int? success = operation.ReportsResult && effect is TableEffect.Store or TableEffect.Remove
                    ? SplitSuccess(op, outputSlot) : null;

                if (store && operation.TextKey && (key & (Origins | Lifetime.Shared | Lifetime.Row)) != 0)
                    throw Escape("possible reference escape through a dictionary key");
                // Union and symmetric difference can retain source elements.
                // Consume a mutable reference source to prevent two independent owners.
                if (effect == TableEffect.Combine && retainSource)
                    Attach(table, item, destination: "a reference set merge");
                else if (store && !operation.ScalarValue && !operation.TextValue)
                    Attach(table, item, destination: operation.Set ? "a set element store" : "a dictionary value store");
                else
                {
                    if (store && operation.TextValue && (item & (Origins | Lifetime.Shared | Lifetime.Row)) != 0)
                        throw Escape(operation.Set ? "possible reference escape through a set element"
                            : "possible reference escape through a dictionary value");
                    ChangeContents(table);
                }
                // Remove(key, out value) ends old views first. A second key
                // may still name the removed object, so it remains shared.
                if (hasOutput) values[outputSlot] = ReadValue();
                if (success is int target) return target;
                if (operation.ReportsResult) values.Add(Lifetime.Outer);
                return op.End;
            }

            ScopeValue NewList() => new(OwnerAtSite(allocation), Sequence:
                allocation == Lifetime.Row ? KnownSequence.LocalRow : KnownSequence.Local);

            void ApplyListCall(ListOperation operation)
            {
                var effect = operation.Effect;
                if (effect == ListEffect.Unsupported)
                    throw Stop("unmodelled list operation " + Short(i.Call!));
                bool store = effect is ListEffect.Append or ListEffect.Insert or ListEffect.Replace;
                Lifetime item = store ? Pop() : Lifetime.None;
                for (int n = store ? 1 : 0; n < operation.Arity; n++) Pop();

                if (effect == ListEffect.Construct)
                {
                    values.Add(NewList());
                    return;
                }

                var receiver = PopValue();
                var list = receiver.Life;
                if ((list & Origins) == 0 || (list & Lifetime.Outer) != 0)
                    throw Stop("list operation without a tracked receiver");
                // Interface and wrapper reads can dispatch to user code.
                if (operation.Indirect && receiver.Sequence == KnownSequence.Unknown)
                    throw Stop("a read-only list view requires an exact local List<T>");

                if (effect == ListEffect.Metadata) { values.Add(Lifetime.Outer); return; }
                if (effect == ListEffect.Read && operation.Scalar)
                {
                    AccessElement(list, write: false);
                    values.Add(Lifetime.Outer);
                    return;
                }

                if (effect is ListEffect.Read or ListEffect.Wrap or ListEffect.CopyList
                    or ListEffect.CopyArray or ListEffect.Search or ListEffect.Enumerate)
                {
                    if ((list & Lifetime.Direct) != 0) EndLoans(origins.Expand(list));
                    var shared = SharedChild(list);
                    values.Add(effect switch
                    {
                        ListEffect.Wrap => Fresh(shared | (allocation & Lifetime.Row)) with
                            { Sequence = receiver.Sequence == KnownSequence.Unknown ? KnownSequence.Unknown : KnownSequence.Wrapper },
                        ListEffect.Enumerate => Fresh(shared) with { Sequence = KnownSequence.Cursor },
                        ListEffect.Read => Fresh(shared),
                        ListEffect.CopyList => NewList(),
                        ListEffect.CopyArray => OwnerAtSite(allocation),
                        _ => Lifetime.Outer
                    });
                    return;
                }

                if (!contract.AllowsExclusive(list, move: false))
                    throw Escape("list mutation requires exclusive access");
                if (allocation == Lifetime.Row && receiver.Sequence != KnownSequence.LocalRow &&
                    effect is ListEffect.Append or ListEffect.Insert or ListEffect.Resize && !UsesCollectionHome(m, i))
                    throw Escape("possible arena escape through a list backing array");
                if (store && !operation.Scalar && !operation.Text)
                    Attach(list, item, destination: "a list element store",
                        sameScope: allocation == Lifetime.Row && receiver.Sequence == KnownSequence.LocalRow);
                else
                {
                    if (operation.Text && store && (item & (Origins | Lifetime.Shared | Lifetime.Row)) != 0)
                        throw Escape("possible reference escape through a list element");
                    if (effect == ListEffect.Replace && operation.Scalar)
                        AccessElement(list, write: true);
                    else
                        ChangeContents(list);
                }
                if (operation.ReturnsValue) values.Add(Lifetime.Outer);
            }

            // An exception can run the finally with the object as it is here.
            foreach (var block in cleanups)
                if (block.Start == pc)
                {
                    // Only the check counts: this path leaves the method.
                    var kept = values.ToList();
                    Dispose(block, allocation);
                    values = kept;
                }
            void CheckOpen(ScopeValue value)
            {
                if (value.Outside.Disposed) throw new PossibleEscape(Diagnostic("possible use after Dispose"));
                if (value.Outside.Uncertain) throw Stop("a framework object that a helper or another object may have disposed");
            }

            void Link(OutsideObject operands)
            {
                for (int k = 0; k < values.Count; k++)
                    values[k] = values[k] with { Outside = values[k].Outside.LinkedBy(operands) };
            }

            void Mark(Func<OutsideObject, bool> affected, Func<OutsideObject, OutsideObject> change)
            {
                for (int k = 0; k < values.Count; k++)
                    if (!values[k].Outside.Plain && affected(values[k].Outside))
                        values[k] = values[k] with { Outside = change(values[k].Outside) };
            }

            // Code that this checker does not see can close what it was given
            // and everything that others can name.
            void RunOpen(OutsideObject given)
            {
                call.Effects = call.Effects with { DisposesInput = true, RunsOpen = true };
                Mark(v => v.External || v.MayReach(given), v => v with { Uncertain = true });
            }

            void Share(OutsideObject given)
            {
                if (given.Input) call.Effects = call.Effects with { SharesInput = true };
                Mark(v => v.MayReach(given), v => v with { Shared = true });
            }

            // A reference obtained elsewhere may name the same object, now or later.
            void DisposeGiven(OutsideObject given)
            {
                if (given.Shared) throw Stop("disposing a framework object that other code may share");
                if (given.Input) call.Effects = call.Effects with { DisposesInput = true };
                if (given.Open) RunOpen(given);
            }

            // One bit for each creating call. In a loop, older references
            // name an earlier object.
            ulong OutsideSite()
            {
                if (!outsideSites.TryGetValue(pc, out int site))
                {
                    if (outsideSites.Count == 64) throw Stop("more than 64 framework objects");
                    outsideSites.Add(pc, site = outsideSites.Count);
                }
                Mark(_ => true, v => v.Renew(1UL << site));
                return 1UL << site;
            }

            static bool MadeHere(ScopeValue value) => value.Null || value.Outside.Plain ||
                value.Outside is { Known: true, Open: false, Input: false };

            // A helper may dispose the objects it gets or store one in
            // another. Its result may name or hold one of them.
            OutsideObject AfterHelper(OutsideObject given, OutsideEffects effects)
            {
                Link(given);
                if (effects.SharesInput) Share(given);
                if (effects.RunsOpen) RunOpen(given);
                if (effects.DisposesInput)
                {
                    DisposeGiven(given);
                    Mark(v => v.MayReach(given), v => v with { Uncertain = true });
                }
                return new(effects.ReturnsKnown ? OutsideSite() : 0, given.Objects | given.Related,
                    Uncertain: effects.DisposesInput && (given.Known || given.External), Input: given.Input,
                    Shared: effects.ReturnsShared || given.Shared || effects.SharesInput && given.Known,
                    Open: effects.ReturnsOpen || given.Open);
            }

            // Strings are immutable, so a framework member may keep one.
            int OutsideArguments(Callee callee)
            {
                bool receiver = callee.HasThis && i.Code != ILOpCode.Newobj;
                int count = callee.Sig.ParameterTypes.Length + (receiver ? 1 : 0);
                if (values.Count - slots < count) return -1;
                for (int k = 0; k < count; k++)
                {
                    var life = values[values.Count - count + k].Life;
                    int parameter = k - (receiver ? 1 : 0);
                    bool text = parameter >= 0 ? callee.Sig.ParameterTypes[parameter] == "String"
                        : callee.Key.StartsWith("System.String::", StringComparison.Ordinal);
                    if ((life & ~Lifetime.Outer) != 0 && !(text && (life & Lifetime.Row) == 0)) return -1;
                }
                return count;
            }

            if (i.Argument >= 0 && contract.TakesSlot(i.Argument))
                values.Add(new ScopeValue(Lifetime.None, SlotAddress: locals + i.Argument));
            else if (i.Argument >= 0) Load(locals + i.Argument);
            else if (i.LoadsLocal) Load(i.Local);
            else if (i.StoresLocal)
            {
                if (i.Local == scope?.Slot) throw Stop("overwriting the active scope");
                Store(i.Local);
            }
            else switch (i.Code)
            {
                case ILOpCode.Nop: break;
                case ILOpCode.Starg: case ILOpCode.Starg_s:
                    if (contract.TakesSlot(i.Operand)) throw Stop("rebinding a ref parameter");
                    Store(locals + i.Operand);
                    break;
                case ILOpCode.Ldloca: case ILOpCode.Ldloca_s:
                case ILOpCode.Ldarga: case ILOpCode.Ldarga_s:
                    bool argument = i.Code is ILOpCode.Ldarga or ILOpCode.Ldarga_s;
                    int slot = argument ? locals + i.Operand : i.Local;
                    if (slot == scope?.Slot) values.Add(Lifetime.ScopeAddress);
                    else if (!argument && m.IsFSharp && localTypes[slot] == TemporaryBuilder && UsesZeroCore())
                        values.Add(Lifetime.Outer); // stateless value-type builder
                    else if (instructions[i.End].Call == OpenScopeCall) values.Add(Lifetime.Outer);
                    else if (ownership && instructions[i.End] is { Code: ILOpCode.Call or ILOpCode.Callvirt,
                        Call: QueueTryPeek or StackTryPeek or TryDequeue or TryPop } attempt)
                    {
                        // The call assigns the variable even when it returns false.
                        Invalidate(origins.LocalViews(slot), move: false);
                        Next(ApplyQueueStackCall(attempt, slot));
                        continue;
                    }
                    else if (ownership && instructions[i.End] is { Code: ILOpCode.Call or ILOpCode.Callvirt,
                        Call: TryGetDictionaryValue or RemoveDictionaryValue or TryGetSetValue } lookup)
                    {
                        Invalidate(origins.LocalViews(slot), move: false);
                        Next(ApplyTableCall(lookup, slot));
                        continue;
                    }
                    else if (ownership && instructions[i.End] is
                        { Code: ILOpCode.Call, Call: ListNext or ListCurrent or ListDispose or SetNext or SetCurrent or SetDispose
                            or QueueNext or QueueCurrent or QueueDispose or StackNext or StackCurrent or StackDispose } cursorOp)
                    {
                        var member = world.Resolve(m, MetadataTokens.EntityHandle(cursorOp.Operand));
                        RequireFrameworkMember(member);
                        Load(slot);
                        var cursor = PopValue();
                        if (cursor.Sequence != KnownSequence.Cursor || member.TypeArgs is not [var cursorElement])
                            throw Stop("untracked collection enumerator");
                        if (cursorOp.Call is not (ListDispose or SetDispose or QueueDispose or StackDispose))
                            values.Add(cursorOp.Call is ListCurrent or SetCurrent or QueueCurrent or StackCurrent && !PrimitiveRules.Scalar(cursorElement)
                                ? Fresh(cursor.Life) : Lifetime.Outer);
                        Next(cursorOp.End);
                        continue;
                    }
                    else if (ownership && ArenaOperation(instructions, i.End) is { } arenaOp &&
                        PrimitiveArenaMember(m, arenaOp))
                    {
                        // Copies of the value-type handle share one arena header.
                        Load(slot);
                        var arenaReceiver = PopValue();
                        var handle = arenaReceiver.Life;
                        if ((handle & Origins) == 0 || (handle & Lifetime.Outer) != 0)
                            throw Stop("untracked ArenaList handle");
                        for (int at = i.End; at < arenaOp.Pc; at = instructions[at].End)
                        {
                            LoadSimple(instructions[at]);
                            Pop();
                        }
                        if (arenaOp.Call == ArenaStorage)
                        {
                            if (instructions[arenaOp.End] is { Code: ILOpCode.Call, Call: AsReadOnlySpan } readOnlyArena &&
                                ScalarSpanOperation(m, readOnlyArena))
                            {
                                values.Add(Fresh(BorrowRange(handle, 0, null, readOnly: true)));
                                Next(readOnlyArena.End);
                                continue;
                            }
                            if (!contract.AllowsExclusive(handle, move: false))
                                throw Escape("mutable ArenaList span requires exclusive access");
                            values.Add(Fresh(BorrowRange(handle, 0, null, readOnly: false)));
                        }
                        else
                        {
                            if (arenaOp.Call is ArenaAdd or ArenaRemove or ArenaClear or ArenaSet)
                            {
                                if (!contract.AllowsExclusive(handle, move: false))
                                    throw Escape("ArenaList mutation requires exclusive access");
                                // Add can replace the shared header's buffer with one
                                // that scope disposal frees. LocalRow must hold on every path.
                                if (arenaOp.Call == ArenaAdd && allocation == Lifetime.Row &&
                                    arenaReceiver.Sequence != KnownSequence.LocalRow)
                                    throw Escape("possible arena escape through ArenaList backing storage");
                                ChangeContents(handle);
                            }
                            else Whole(handle);
                            if (arenaOp.Call is not (ArenaClear or ArenaSet)) values.Add(Lifetime.Outer);
                        }
                        Next(arenaOp.End);
                        continue;
                    }
                    else if (ownership && SpanOperation(instructions, i.End) is { } operationOnSpan)
                    {
                        bool constructor = operationOnSpan.Call is ArraySpanCtor or ArrayReadOnlyCtor
                            or FullSpanCtor or FullReadOnlyCtor;
                        if (!constructor) Load(slot);
                        for (int at = i.End; at < operationOnSpan.Pc; at = instructions[at].End)
                            LoadSimple(instructions[at]);
                        if (constructor) values[slot] = Fresh(Slice(operationOnSpan));
                        else if (operationOnSpan.Call is SpanSlice or ReadOnlySlice or SpanTail or ReadOnlyTail)
                            values.Add(Fresh(Slice(operationOnSpan)));
                        else
                        {
                            if (!ScalarSpanOperation(m, operationOnSpan)) throw Stop("unsupported span element");
                            switch (operationOnSpan.Call)
                            {
                                case SpanEnumerator or ReadOnlyEnumerator:
                                case SpanCurrent or ReadOnlyCurrent:
                                    var source = Pop();
                                    if (!origins.IsRange(source)) throw Stop("untracked span iterator source");
                                    bool current = operationOnSpan.Call is SpanCurrent or ReadOnlyCurrent;
                                    bool shared = (source & Lifetime.Shared) != 0 ||
                                        operationOnSpan.Call is ReadOnlyEnumerator or ReadOnlyCurrent;
                                    values.Add(Fresh(current
                                        ? BorrowRange(source, null, 1, shared)
                                        : BorrowRange(source, 0, null, shared, cursorSite: pc)));
                                    break;
                                case SpanMoveNext or ReadOnlyMoveNext:
                                    var cursor = Pop();
                                    if (!origins.IsRange(cursor)) throw Stop("untracked span enumerator");
                                    var priorItems = origins.Descendants(cursor);
                                    for (int k = 0; k < values.Count; k++)
                                        if ((values[k].Life & priorItems) != 0)
                                            values[k] = values[k] with { Window = IterationWindow.Ended };
                                    values.Add(Lifetime.Outer);
                                    break;
                                default:
                                    bool item = operationOnSpan.Pc != i.End;
                                    if (item) Pop();
                                    var range = RangeAddress();
                                    if (!item) values.Add(Lifetime.Outer);
                                    else
                                    {
                                        // Taking the address is shared until its first write.
                                        // Keep the parent span live and distinguish copied refs
                                        // from a second lookup of the same element.
                                        var spanElement = origins.Reborrow(range, LiteralBefore(operationOnSpan.Pc), 1,
                                            ArrayRange.Reference, out _);
                                        values.Add(Fresh(spanElement | (range & Lifetime.Row) | Lifetime.Shared) with
                                            { Reserved = contract.AllowsExclusive(range, move: false), Identity = NewIdentity() });
                                    }
                                    break;
                            }
                        }
                        Next(operationOnSpan.End);
                        continue;
                    }
                    else if (ownership && PrimitiveRules.Scalar(argument ? argumentTypes[i.Operand] : localTypes[slot]))
                        values.Add(Address(origins.Local(slot) | Lifetime.Direct, 0));
                    else if (general && ownership && (OwnershipReference(argument ? argumentTypes[i.Operand] : localTypes[slot]) ||
                        ScalarSpan(argument ? argumentTypes[i.Operand] : localTypes[slot])))
                        values.Add(new ScopeValue(Lifetime.None, SlotAddress: slot));
                    else throw Stop(argument ? "an address of an argument" : "an address of a local");
                    break;
                case ILOpCode.Ldnull:
                    values.Add(general ? ScopeValue.NullReference : Lifetime.Outer);
                    break;
                case ILOpCode.Ldstr:
                case >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_r8:
                    values.Add(Lifetime.Outer);
                    break;
                case ILOpCode.Dup:
                    var top = Identified(PopRaw());
                    values.Add(top);
                    values.Add(top);
                    break;
                case ILOpCode.Pop: Pop(); break;
                case ILOpCode.Box:
                    // F# emits box even for an existing reference. Keep its
                    // lifetime on the stack, including a live row reference.
                    string type = m.TypeName(MetadataTokens.EntityHandle(i.Operand));
                    if (!world.AmbiguousStorage.Contains(type) && OwnershipReference(type))
                        break;
                    if ((Pop() & (Origins | Lifetime.Shared)) != 0) throw Stop("boxing a tracked reference");
                    values.Add(allocation | Lifetime.Outer);
                    break;
                case ILOpCode.Call when i.Call == TemporaryValue && BuilderMember(m, i):
                    values.Add(Lifetime.Outer);
                    break;
                case ILOpCode.Newobj when m.IsFSharp && allocation == Lifetime.Outer &&
                    instructions[i.End] is { Call: TemporaryDelay } delay &&
                    instructions[delay.End] is { Call: TemporaryRun } run &&
                    !targets.Contains(delay.Pc) && !targets.Contains(run.Pc) &&
                    TemporaryCallback(m, i, delay, run) is { } invoke:
                    var callbackCtor = world.Resolve(m, MetadataTokens.EntityHandle(i.Operand));
                    for (int n = 0; n < callbackCtor.Sig.ParameterTypes.Length + 2; n++)
                        if (Pop() != Lifetime.Outer) throw Stop("a tracked temporary callback capture");
                    analysis.Opened = true;
                    var callback = analysis.Invoke(invoke, Lifetime.Row, [Lifetime.Outer, Lifetime.Outer],
                        call, pc, builderBody: true);
                    if (callback.Returns == Lifetime.None) continue;
                    values.Add(Lifetime.Outer); // Run copies the supported result
                    Next(run.End);
                    continue;
                case ILOpCode.Ldfld or ILOpCode.Ldflda when call.BuilderBody &&
                    FieldOwner(FieldName(m, i.Operand)) == DeclaringType(method) &&
                    FieldTypeOf(m, i.Operand) is { } capture &&
                    (i.Code == ILOpCode.Ldflda ? capture == TemporaryBuilder :
                        capture == "String" || TemporaryScalar(capture)):
                    if (Pop() != Lifetime.Outer) throw Stop("a tracked closure field");
                    values.Add(Lifetime.Outer);
                    break;
                case ILOpCode.Call when temporary && i.Call is TemporaryReturn or TemporaryText or TemporaryZero &&
                    BuilderMember(m, i):
                    // Return alone wraps a value. Only the matched Finish (or
                    // the library's Run around Invoke) promotes the string.
                    string resultType = i.Call switch
                    {
                        TemporaryText => "String",
                        TemporaryZero => FSharpUnit,
                        _ => world.Resolve(m, MetadataTokens.EntityHandle(i.Operand)).MethodArgs is [var t]
                            && TemporaryScalar(t) ? t : throw Stop("unsupported temporary result type")
                    };
                    if (i.Call != TemporaryZero) Pop();
                    if (Pop() != Lifetime.Outer) throw Stop("unexpected temporary builder receiver");
                    if (call.BuilderBody)
                    {
                        if (instructions[i.End].Code != ILOpCode.Ret || targets.Contains(i.End))
                            throw Stop("expected a direct temporary builder result");
                        values.Add(Lifetime.Outer);
                        break;
                    }
                    if (scope is not { Temporary: true } ||
                        FollowTemporaryReturn(instructions, i.End, scope.End) is not { } finish ||
                        finish.Call != TemporaryFinish || !BuilderMember(m, finish) ||
                        world.Resolve(m, MetadataTokens.EntityHandle(finish.Operand)).MethodArgs is not [var outputType] ||
                        outputType != resultType || Pop() != Lifetime.ScopeAddress)
                        throw Stop("expected Finish on the active temporary scope");
                    values.Add(Lifetime.Outer);
                    Next(finish.End);
                    continue;
                case ILOpCode.Call when temporary && i.Call == "Microsoft.FSharp.Collections.ArrayModule::ZeroCreate(Int32)!!0[]`1"
                    && ZeroLoanMember(world.Resolve(m, MetadataTokens.EntityHandle(i.Operand)), "FSharp.Core"):
                case ILOpCode.Newarr:
                    Pop();
                    if (contract.Checked) values.Add(new ScopeValue(OwnerAtSite(allocation),
                        ScalarArray: i.Code == ILOpCode.Newarr && PrimitiveRules.Scalar(Primitive(m.TypeName(MetadataTokens.EntityHandle(i.Operand))))));
                    else values.Add(new ScopeValue(allocation | Lifetime.Outer, Outside:
                        general && !PlainArray(m.TypeName(MetadataTokens.EntityHandle(i.Operand)) + "[]") ? new(OutsideSite(), 0) : default));
                    break;
                case ILOpCode.Call when i.Call == StringAsSpan && !targets.Contains(i.End) &&
                    ZeroStringCopy(m, i, instructions[i.End]):
                    Pop();
                    values.Add(allocation | Lifetime.Outer);
                    Next(instructions[i.End].End);
                    continue;
                case ILOpCode.Newobj when contract.Checked && i.Call == "System.Object::.ctor()Void":
                    RequireFrameworkMember(world.ResolveMethod(m, MetadataTokens.EntityHandle(i.Operand)));
                    values.Add(OwnerAtSite(allocation));
                    break;
                case ILOpCode.Newobj when i.Call is "System.String::.ctor(Char,Int32)Void" or "System.Object::.ctor()Void":
                    if (i.Call == "System.String::.ctor(Char,Int32)Void") { Pop(); Pop(); }
                    values.Add(allocation | Lifetime.Outer);
                    break;
                case ILOpCode.Call when ownership && i.Call == AsReadOnlySpan:
                    if (!ScalarSpanOperation(m, i)) throw Stop("unsupported span conversion");
                    values.Add(Fresh(BorrowRange(Pop(), 0, null, readOnly: true)));
                    break;
                case ILOpCode.Tail when ownership && instructions[i.End] is { Code: ILOpCode.Call or ILOpCode.Callvirt } tail &&
                    (ListOperationSite(tail.Call) || tail.Call == ListStorage || TableSite(tail.Call) || QueueStackSite(tail.Call)
                        || PersistentSite(tail.Call)) && instructions[tail.End].Code == ILOpCode.Ret:
                    break;
                case ILOpCode.Call or ILOpCode.Callvirt when ownership && PersistentSite(i.Call):
                    ApplyPersistentCall();
                    break;
                case ILOpCode.Newobj or ILOpCode.Call or ILOpCode.Callvirt when ownership && QueueStackSite(i.Call):
                    Next(ApplyQueueStackCall(i));
                    continue;
                case ILOpCode.Newobj or ILOpCode.Call or ILOpCode.Callvirt when ownership && TableSite(i.Call):
                    Next(ApplyTableCall(i));
                    continue;
                case ILOpCode.Newobj or ILOpCode.Call or ILOpCode.Callvirt when (ownership || temporary) && ListOperationSite(i.Call):
                    ApplyListCall(ListOwnershipOperation(m, i));
                    break;
                case ILOpCode.Call when ownership && i.Call == ArenaCreate && PrimitiveArenaMember(m, i):
                    Pop(); // capacity
                    Pop(); // arena
                    values.Add(NewList());
                    break;
                case ILOpCode.Call when ownership && i.Call == ListStorage:
                    if (!PrimitiveListStorage(m, i)) throw Stop("only framework spans of primitive list elements are supported");
                    if (instructions[i.End] is { Code: ILOpCode.Call, Call: AsReadOnlySpan } readOnlyList &&
                        ScalarSpanOperation(m, readOnlyList))
                    {
                        values.Add(Fresh(BorrowRange(Pop(), 0, null, readOnly: true)));
                        Next(readOnlyList.End);
                        continue;
                    }
                    values.Add(Fresh(BorrowRange(Pop(), 0, null, readOnly: false)));
                    break;
                case ILOpCode.Newobj when ownership && i.Call is ArraySpanCtor or ArrayReadOnlyCtor
                    or FullSpanCtor or FullReadOnlyCtor:
                case ILOpCode.Call when ownership && i.Call is ArrayAsSpan or ArrayAsSpanTail
                    or ArrayAsSpanFull or ArrayToSpan or ArrayToReadOnly:
                    // No writable view is exposed when the constructor
                    // result is immediately converted to ReadOnlySpan<T>.
                    if (instructions[i.End] is { Code: ILOpCode.Call, Call: AsReadOnlySpan } conversion &&
                        ScalarSpanOperation(m, conversion))
                    {
                        values.Add(Fresh(Slice(i, readOnly: true)));
                        Next(conversion.End);
                        continue;
                    }
                    values.Add(Fresh(Slice(i)));
                    break;
                case ILOpCode.Newobj when !ownership &&
                    world.Resolve(m, MetadataTokens.EntityHandle(i.Operand)) is var plainCtor && DirectHelper(plainCtor) &&
                    OwnershipOf(plainCtor.RequireDefinition()) == default:
                    // The body decides what happens to the object and the arguments.
                    // A reader is trusted by the type of the variable, so a class
                    // of the program's own must never get into one.
                    var plain = plainCtor.RequireDefinition();
                    if (IsA(plain.M, plain.M.R.GetTypeDefinition(plain.M.R.GetMethodDefinition(plain.H).GetDeclaringType()),
                            "System.Data.Common.DbDataReader") != false)
                        throw Stop("making a data reader");
                    var made = new Lifetime[plainCtor.Sig.ParameterTypes.Length + 1];
                    OutsideObject given = default;
                    ulong madeHere = 0;
                    for (int k = made.Length - 1; k > 0; k--)
                    {
                        var value = PopValue();
                        CheckOpen(value);
                        if (!value.Outside.Plain) given = given.Join(value.Outside);
                        made[k] = value.Life;
                        if (k < 64 && MadeHere(value)) madeHere |= 1UL << k;
                        if ((made[k] & ~(Lifetime.Row | Lifetime.Outer)) != 0)
                            throw Stop("passing a tracked reference to a constructor");
                    }
                    made[0] = allocation | Lifetime.Outer;
                    var built = analysis.Invoke(plain, allocation, made, call, pc, made: madeHere);
                    if (built.Returns == Lifetime.None) continue; // wait for a normal return
                    if (general) ReleaseOpen |= Disposable(plain.Key[..plain.Key.IndexOf("::", StringComparison.Ordinal)]);
                    values.Add(new ScopeValue(made[0], Outside: general
                        ? AfterHelper(given, built.Effects) with { Objects = OutsideSite(), Open = true } : default));
                    break;
                // F# emits tail. before a returned interface call. Leave the
                // call itself to verify the receiver and any caller-specific trust.
                case ILOpCode.Tail when general && ownership && world.ReceiverSlots.Count != 0 &&
                    instructions[i.End] is { Code: ILOpCode.Callvirt } dispatch &&
                    instructions[dispatch.End].Code == ILOpCode.Ret &&
                    world.ResolveMethod(m, MetadataTokens.EntityHandle(dispatch.Operand)).Def is { } dispatchSlot &&
                    world.ReceiverSlots.ContainsKey(dispatchSlot):
                case ILOpCode.Tail when general && instructions[i.End] is { Code: ILOpCode.Call or ILOpCode.Callvirt } last &&
                    instructions[last.End].Code == ILOpCode.Ret && (PoolSite(last.Call) || OutsideCall(m, last) != null):
                    break; // the call itself checks its arguments
                case ILOpCode.Call or ILOpCode.Callvirt when general && PoolSite(i.Call):
                    try { RequirePool(m, i); }
                    catch (Unsupported problem) { throw Stop(problem.Message); }
                    if (i.Call == PoolShared)
                    {
                        values.Add(new ScopeValue(Lifetime.Outer, Sequence: KnownSequence.SharedPool));
                        break;
                    }
                    if (!contract.Checked) throw Stop("a pooled array in a helper without ownership marks");
                    if (i.Call == PoolReturn) Pop(); // clearArray
                    var pooledValue = PopRaw(); // the array, or the length to rent
                    var pooled = pooledValue.Life;
                    if (PopValue().Sequence != KnownSequence.SharedPool)
                        throw Stop("only ArrayPool<T>.Shared is supported");
                    if (i.Call == PoolRent)
                    {
                        ReleaseOpen = true;
                        values.Add(new ScopeValue(OwnerAtSite(allocation), ScalarArray: true));
                        break;
                    }
                    // Return(null) throws before the transfer. Only the
                    // non-null alternative can reach the normal successor.
                    if (pooledValue.Null) continue;
                    // Arrays rented on different passes share one bit here.
                    if ((pooled & Origins & repeatedSites) is var again && again != 0 &&
                        values.Count(v => (v.Life & again) != 0) > 1)
                        throw Stop("several arrays rented at one place in a loop");
                    Whole(pooled);
                    if (!contract.AllowsExclusive(pooled, move: true))
                        throw Escape("returning an array to the pool requires an owned reference");
                    Invalidate(origins.Expand(pooled), move: true);
                    break;
                case ILOpCode.Call when ownership && general && i.Call is SpanCopyTo or ReadOnlyCopyTo or ArrayCopyToSpan:
                    if (!ScalarSpanOperation(m, i)) throw Stop("unsupported span element");
                    var targetSpan = Pop();
                    if (!origins.IsRange(targetSpan)) throw Stop("expected a tracked span destination");
                    Lifetime copySource;
                    if (i.Call == ArrayCopyToSpan)
                    {
                        var inputArray = PopValue();
                        if (!inputArray.ScalarArray) throw Stop("CopyTo requires a primitive array");
                        copySource = inputArray.Life;
                        Whole(copySource);
                    }
                    else
                    {
                        // Read the receiver slot after evaluating the destination,
                        // which may have ended the source loan.
                        Load(PopSlot());
                        copySource = RangeAddress();
                    }
                    RequireWritableSpan(targetSpan);
                    UseSpan(targetSpan, write: true);
                    Write(targetSpan);
                    if (origins.MayAlias(copySource, targetSpan))
                        throw Escape("possible alias in a mutable borrow");
                    break;
                case ILOpCode.Call or ILOpCode.Callvirt when ownership && general && i.Call is
                    "System.Array::CopyTo(System.Array,Int32)Void" or
                    "System.Array::CopyTo(System.Array,Int64)Void":
                case ILOpCode.Call when ownership && general && i.Call is
                    "System.Array::Copy(System.Array,System.Array,Int32)Void" or
                    "System.Array::Copy(System.Array,Int32,System.Array,Int32,Int32)Void" or
                    "System.Buffer::BlockCopy(System.Array,Int32,System.Array,Int32,Int32)Void":
                    var copy = world.Resolve(m, MetadataTokens.EntityHandle(i.Operand));
                    RequireFrameworkMember(copy);
                    bool indexed = copy.Sig.ParameterTypes.Length == 5;
                    Pop();
                    if (indexed) Pop();
                    var destination = PopValue();
                    if (indexed) Pop();
                    var sourceArray = PopValue();
                    if (!sourceArray.ScalarArray || !destination.ScalarArray)
                        throw Stop(Short(copy.Key)["System.".Length..].Replace("::", ".") + " requires primitive arrays");
                    Whole(sourceArray.Life);
                    Whole(destination.Life);
                    Write(origins.Expand(destination.Life));
                    break;
                case ILOpCode.Callvirt when general && ownDisposals.TryGetValue(pc, out var ownDispose):
                    var ending = PopValue();
                    if ((ending.Life & ~Lifetime.Outer) != 0) throw Stop("a using of a tracked reference");
                    AfterHelper(ending.Outside, analysis.Invoke(ownDispose, allocation, [ending.Life], call, pc).Effects);
                    break;
                case ILOpCode.Newobj or ILOpCode.Call or ILOpCode.Callvirt when general &&
                    OutsideCall(m, i) is { } outside && OutsideArguments(outside) is var inputCount and >= 0:
                    if (Disposal(outside))
                    {
                        // Disposing twice is allowed.
                        var receiver = PopValue();
                        var closed = receiver.Outside;
                        if (closed.Objects == 0 && !receiver.Null)
                        {
                            var from = targets.Contains(pc) ? null : preceding.GetValueOrDefault(pc);
                            string? variable = from == null ? null : from.LoadsLocal ? localTypes[from.Local]
                                : from.Argument >= 0 ? argumentTypes[from.Argument] : null;
                            if (variable == null || !OutsideVariable(m, variable))
                                throw Stop("open virtual dispatch to " + Short(outside.Key));
                        }
                        // A class of the program's own may stay usable.
                        bool final = !closed.Open && (FinalWhenClosed(outside) || MemberName(outside) == "Dispose()Void");
                        DisposeGiven(closed);
                        for (int k = 0; k < values.Count; k++)
                            values[k] = values[k] with { Outside = values[k].Outside.AfterDispose(closed, final) };
                        break;
                    }
                    OutsideObject operands = default;
                    int linked = 0;
                    for (int n = 0; n < inputCount; n++)
                    {
                        var operand = PopValue();
                        if (!ReadsAfterDispose(outside))
                        {
                            if (operand.Outside.Disposed && !ThrowsWhenClosed(outside))
                                throw Stop("a member that may work after Dispose");
                            CheckOpen(operand);
                        }
                        if (operand.Outside.Plain) continue;
                        operands = operands.Join(operand.Outside);
                        if (operand.Outside.Known || operand.Outside.Input) linked++;
                    }
                    if (linked > 1) Link(operands);
                    if (operands.Open) RunOpen(operands);
                    bool constructs = i.Code == ILOpCode.Newobj, isStatic = !constructs && !outside.HasThis;
                    if (isStatic && linked > 0)
                    {
                        Share(operands);
                        operands = operands with { Shared = true };
                    }
                    string madeType = constructs ? "" : outside.Sig.ReturnType;
                    if (madeType == "Void") break;
                    AnyReader(madeType);
                    if (madeType == "String" || PrimitiveRules.Scalar(madeType)) { values.Add(Lifetime.Outer); break; }
                    ReleaseOpen |= Disposable(i.Code == ILOpCode.Newobj
                        ? outside.Key[..outside.Key.IndexOf("::", StringComparison.Ordinal)] : madeType);
                    // Any other result may be an object that somebody else set,
                    // unless it comes from one that was made here.
                    bool elsewhere = !constructs && !Creates(outside) &&
                        (isStatic || operands is not { Known: true, External: false, Open: false });
                    ulong site = OutsideSite();
                    values.Add(new ScopeValue(Lifetime.Outer,
                        Outside: PlainArray(madeType) || Constant(outside) ? new(site, 0, Plain: true)
                            : new(site, operands.Objects | operands.Related, Input: operands.Input,
                                Shared: operands.Shared || elsewhere, Open: operands.Open || elsewhere)));
                    break;
                case >= ILOpCode.Conv_i1 and <= ILOpCode.Conv_u8 when general && values.Count > slots && values[^1].Life == Lifetime.Outer:
                case ILOpCode.Conv_u1 or ILOpCode.Conv_u2 or ILOpCode.Conv_r_un or ILOpCode.Neg or ILOpCode.Not
                    when general && values.Count > slots && values[^1].Life == Lifetime.Outer:
                    Pop();
                    values.Add(Lifetime.Outer);
                    break;
                case >= ILOpCode.Div and <= ILOpCode.Shr_un when general && values.Count > slots + 1 &&
                    values[^1].Life == Lifetime.Outer && values[^2].Life == Lifetime.Outer:
                    Pop(); Pop();
                    values.Add(Lifetime.Outer);
                    break;
                case ILOpCode.Isinst or ILOpCode.Castclass when general:
                    AnyReader(m.TypeName(MetadataTokens.EntityHandle(i.Operand)));
                    var converted = PopRaw(); // the same object, or null
                    values.Add(i.Code == ILOpCode.Isinst && !converted.Null ? converted with { MaybeNull = true, Test = 0 } : converted);
                    break;
                case ILOpCode.Throw when general:
                    // A catch block here or in a caller sees an untracked object.
                    var thrown = PopValue();
                    if ((thrown.Life & ~Lifetime.Outer) != 0) throw Stop("throwing a tracked reference");
                    Share(thrown.Outside);
                    if (handlers.Count != 0) Unwind(pc, active, values);
                    continue;
                case ILOpCode.Rethrow when general:
                    continue;
                case ILOpCode.Endfinally when general && active is { } finished:
                    if (finished.Target == HandlerRun.Unwinding) Unwind(pc, finished.Outer, values);
                    else LeaveTo(pc, finished.Target, finished.Outer, values.GetRange(0, slots));
                    continue;
                case ILOpCode.Newobj when contract.Checked:
                    // Only a verified local constructor that calls Object()
                    // and copies arguments into owned fields can form a root.
                    var ctor = world.Resolve(m, MetadataTokens.EntityHandle(i.Operand));
                    var links = new Dictionary<int, int>();
                    if (!DirectHelper(ctor) || !PlainSentinelCtor(m, ctor, links)
                        || m.HasOwnership(ctor.RequireDefinition().H) || links.Keys.Any(token => !OwnedField(m, token))
                        || links.Values.Distinct().Count() != ctor.Sig.ParameterTypes.Length)
                        throw Stop("constructor must only initialize [Owned] fields");
                    var container = OwnerAtSite(allocation);
                    origins.RegisterContainer(container);
                    var declaring = m.R.GetMethodDefinition(ctor.RequireDefinition().H).GetDeclaringType();
                    foreach (var handle in m.R.GetTypeDefinition(declaring).GetFields())
                    {
                        int token = MetadataTokens.GetToken(handle);
                        if (!OwnedField(m, token)) continue;
                        var place = new Place(container & Origins, token);
                        if (!links.TryGetValue(token, out int arg))
                        {
                            if ((container & repeatedSites) != 0)
                                throw Stop("uninitialized owned field at a repeated allocation site");
                            fields = fields.SetItem(place, FieldFact.Missing);
                        }
                        else if (links.Values.Count(n => n == arg) == 1)
                            fields = fields.SetItem(place, FieldFact.Independent);
                    }
                    for (int k = 0; k < ctor.Sig.ParameterTypes.Length; k++)
                        Attach(container, Pop());
                    values.Add(container);
                    break;
                case ILOpCode.Ldfld when FieldTypeOf(m, i.Operand) is
                    "Boolean" or "Byte" or "SByte" or "Char" or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64":
                    Pop();
                    values.Add(Lifetime.Outer);
                    break;
                case ILOpCode.Ldfld when ownership && FieldTypeOf(m, i.Operand) is { } field &&
                    !field.EndsWith('&') && OwnershipReference(field):
                    CheckReader(field);
                    var parent = Pop();
                    if ((parent & Origins) == 0 || (parent & Lifetime.Outer) != 0)
                        throw Stop("reference field without a tracked parent");
                    RequirePresent(parent, i.Operand);
                    if (OwnedField(m, i.Operand) && contract.AllowsExclusive(parent, move: false))
                    {
                        var root = Independent(parent, i.Operand)
                            ? origins.Project(new Place(parent & Origins, i.Operand)) | (parent & Lifetime.Row)
                            : parent;
                        values.Add(Fresh(ProjectLoan(root)));
                    }
                    else
                    {
                        EndLoans(origins.Expand(parent));
                        values.Add(Fresh(SharedChild(parent)));
                    }
                    break;
                case ILOpCode.Ldflda when ownership && OwnedField(m, i.Operand):
                    if (instructions[i.End] is not { Code: ILOpCode.Ldnull } clear ||
                        instructions[clear.End] is not { Code: ILOpCode.Call, Call: ExchangeReference } exchange)
                        throw Stop("expected a direct Interlocked.Exchange of an [Owned] field with null");
                    var exchangeToken = MetadataTokens.EntityHandle(exchange.Operand);
                    var operation = world.Resolve(m, exchangeToken);
                    if (!FrameworkStaticMember(m, exchangeToken, "System.Threading.Interlocked", "Exchange", "System.Threading") ||
                        !DefinedBy(operation, "System.Private.CoreLib") || operation.HasThis ||
                        operation.MethodArgs is not [var element] || element != FieldTypeOf(m, i.Operand))
                        throw Stop("unrecognized framework field exchange");
                    var owner = Pop();
                    RequirePresent(owner, i.Operand);
                    if (!contract.AllowsExclusive(owner, move: true))
                        throw Escape("moving out of a field requires ownership of the parent");
                    if (!Independent(owner, i.Operand))
                        throw Stop("cannot establish independent ownership of the field");
                    var location = new Place(owner & Origins, i.Operand);
                    var affected = owner | origins.Existing(location);
                    EndViews(affected);
                    fields = fields.SetItem(location, FieldFact.Missing);
                    values.Add(OwnerAtSite(owner));
                    Next(exchange.End);
                    continue;
                case ILOpCode.Ldflda when ownership && FieldTypeOf(m, i.Operand) is { } number && PrimitiveRules.Scalar(number):
                    if (MetadataTokens.EntityHandle(i.Operand) is not { Kind: HandleKind.FieldDefinition } numberField ||
                        (m.R.GetTypeDefinition(m.R.GetFieldDefinition((FieldDefinitionHandle)numberField).GetDeclaringType())
                            .Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout)
                        throw Stop("the address of a field with an unknown or explicit layout");
                    values.Add(Address(Pop(), null, i.Operand));
                    break;
                case ILOpCode.Stfld when ownership && OwnedField(m, i.Operand):
                    var child = Pop();
                    Attach(Pop(), child, i.Operand);
                    break;
                case ILOpCode.Stfld:
                    var storedObject = Publish("an instance field");
                    var holder = PopValue();
                    Hold(storedObject, holder.Outside);
                    var target = holder.Life;
                    Write(target);
                    Invalidate(origins.InnerViews(target, i.Operand), move: false);
                    if ((target & Origins) != 0 && FieldTypeOf(m, i.Operand) is { } stored &&
                        OwnershipReference(stored))
                        throw Stop("replacing a reference field in an exclusive input");
                    break;
                case ILOpCode.Stsfld:
                    Hold(Publish("a static field"), null);
                    break;
                case ILOpCode.Ldelema when ownership:
                    if (!PrimitiveRules.Scalar(Primitive(m.TypeName(MetadataTokens.EntityHandle(i.Operand)))))
                        throw Stop("only primitive array element addresses are supported");
                    Pop();
                    var elements = Pop();
                    var elementRange = new ArrayRange(elements & Origins, LiteralBefore(i.Pc), 1);
                    EndLoans(origins.Conflicts(elementRange)); // a writable span of this element
                    values.Add(Address(elements, elementRange.Start));
                    break;
                case ILOpCode.Ldind_ref when ownership:
                    int readSlot = PopSlot();
                    if (readSlot < locals || !contract.TakesSlot(readSlot - locals))
                        throw Stop("indirect read outside a ref or in parameter");
                    Load(readSlot);
                    break;
                case ILOpCode.Stind_ref when ownership:
                    var replacement = PopRaw();
                    int replaced = PopSlot();
                    if (replaced < locals || !contract.TakesSlot(replaced - locals))
                        throw Stop("indirect assignment outside a ref parameter");
                    if (!contract.RequiresMutable(replaced - locals))
                        throw Escape("assignment through a shared borrow");
                    if ((replacement.Life & Lifetime.Row) != 0) throw Escape("arena escape through a ref parameter");
                    Assign(replaced, replacement);
                    break;
                case >= ILOpCode.Ldind_i1 and <= ILOpCode.Ldind_r8 when ownership:
                case ILOpCode.Ldobj when ownership:
                    RangeAddress();
                    values.Add(Lifetime.Outer);
                    break;
                case >= ILOpCode.Stind_i1 and <= ILOpCode.Stind_r8 when ownership:
                case ILOpCode.Stind_i or ILOpCode.Stobj when ownership:
                    Publish("an array element");
                    WriteIndirect();
                    break;
                case ILOpCode.Ldelem when ownership && OwnershipReference(m.TypeName(MetadataTokens.EntityHandle(i.Operand))):
                case ILOpCode.Ldelem_ref when ownership:
                    Pop();
                    var array = Pop();
                    if ((array & Origins) == 0 || (array & Lifetime.Outer) != 0)
                        throw Stop("reference element without a tracked array");
                    // Different slots can point at the same mutable object.
                    EndLoans(origins.Expand(array));
                    values.Add(Fresh(SharedChild(array)));
                    break;
                case ILOpCode.Stelem when ownership && OwnershipReference(m.TypeName(MetadataTokens.EntityHandle(i.Operand))):
                case ILOpCode.Stelem_ref when ownership:
                    var elementValue = Pop();
                    Pop();
                    Attach(Pop(), elementValue, destination: "a reference array store");
                    break;
                case ILOpCode.Stelem when ownership && !PrimitiveRules.Scalar(Primitive(m.TypeName(MetadataTokens.EntityHandle(i.Operand)))):
                    throw Stop("unrecognized array element store");
                case ILOpCode.Stelem_ref: case ILOpCode.Stelem:
                case >= ILOpCode.Stelem_i and <= ILOpCode.Stelem_r8 when ownership || temporary:
                    var storedElement = Publish("an array element");
                    Pop();
                    var into = PopValue();
                    Hold(storedElement, into.Outside);
                    AccessElement(into.Life, write: true);
                    break;
                case ILOpCode.Ldelem when (ownership || temporary) &&
                    PrimitiveRules.Scalar(Primitive(m.TypeName(MetadataTokens.EntityHandle(i.Operand)))):
                case >= ILOpCode.Ldelem_i1 and <= ILOpCode.Ldelem_r8 when ownership || temporary:
                    Pop(); AccessElement(Pop(), write: false);
                    values.Add(Lifetime.Outer);
                    break;
                case ILOpCode.Conv_i4 when ownership ||
                    temporary && preceding.TryGetValue(pc, out var len) && len.Code == ILOpCode.Ldlen:
                    Pop();
                    values.Add(Lifetime.Outer);
                    break;
                case ILOpCode.Ldlen:
                    Pop();
                    values.Add(Lifetime.Outer);
                    break;
                case ILOpCode.Ceq or ILOpCode.Cgt_un when general && !targets.Contains(pc) && values.Count > slots + 1 &&
                    preceding[pc].Code == ILOpCode.Ldnull:
                    // Unoptimized code stores "x == null" before it branches.
                    PopRaw();
                    bool isNull = PopRaw().Null, equal = i.Code == ILOpCode.Ceq;
                    int about = targets.Contains(preceding[pc].Pc) ? 0 : LoadedSlot(preceding[pc].Pc) + 1;
                    if (addressed.Contains(about - 1)) about = 0;
                    values.Add((!isNull ? new ScopeValue(Lifetime.Outer) : equal ? new ScopeValue(Lifetime.Outer, True: true)
                        : ScopeValue.NullReference) with { Test = equal ? -about : about });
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
                        case OpenTemporary when ZeroLoanMember(
                            world.Resolve(m, MetadataTokens.EntityHandle(i.Operand)), "BflatLib"):
                            if (scope != null || !opens.TryGetValue(pc, out var opened))
                                throw Stop(i.Call == OpenTemporary ? "an unmatched Temporary.Open" : "an unmatched OpenObjectScope");
                            analysis.Opened = true;
                            if (i.Call == OpenScopeCall) Pop();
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
                        case { } text when ReaderOf(text, "::GetString(Int32)String") is { } readerType && TrustedReader(m, readerType):
                            CheckRows(true);
                            Pop(); Pop();
                            values.Add(allocation | Lifetime.Outer);
                            break;
                        case "System.Data.Common.DbDataReader::Read()Boolean" when allocation == Lifetime.Row:
                            throw Stop("advancing a reader in an active object scope");
                        case "System.Data.Common.DbDataReader::Read()Boolean" when TrustedReader(m, DataReader):
                            CheckRows(true);
                            Pop();
                            values.Add(Lifetime.Outer);
                            break;
                        case "System.String::get_Length()Int32":
                            Pop();
                            values.Add(Lifetime.Outer);
                            break;
                        case "System.Console::WriteLine(String)Void":
                        case "System.Object::.ctor()Void":
                            Pop();
                            break;
                        case "System.String::Concat(String,String)String":
                            // An empty operand can make Concat return the other input.
                            var inputs = Pop() | Pop();
                            values.Add(Fresh(allocation | Lifetime.Outer | (inputs & (Origins | Lifetime.Shared | Lifetime.Row))));
                            break;
                        default:
                            var callee = world.ResolveMethod(m, MetadataTokens.EntityHandle(i.Operand));
                            if (general && i.Code == ILOpCode.Call && OwnershipIntrinsic(callee))
                            {
                                foreach (var _ in callee.Sig.ParameterTypes) Pop();
                                if (callee.Sig.ReturnType != "Void") values.Add(Lifetime.Outer);
                                break;
                            }
                            if (i.Code == ILOpCode.Callvirt && callee.Def is { } receiverTarget && Overridable(receiverTarget))
                            {
                                if (!ownership || !general || callee.TypeArgs.Length != 0 ||
                                    world.AmbiguousStorage.Contains(DeclaringType(receiverTarget)) ||
                                    callee.LocalOwner != receiverTarget.M && callee.ReferencedAssembly != Identity(receiverTarget.M))
                                    throw Stop("open virtual dispatch to " + Short(callee.Key));
                                var rule = world.ReceiverSlots.GetValueOrDefault(receiverTarget);
                                bool approvedSlot = method.M == world.Specs && world.Trust.Accepts(receiverTarget, TrustFact.BorrowedReceiver);
                                if (rule == null || !rule.Declared && !approvedSlot && !rule.TrustingCallers.Contains(method))
                                    throw Stop("open virtual dispatch to " + Short(callee.Key));
                                if (rule.Problem != null) throw Stop(rule.Problem);
                                bool trustAll = approvedSlot && world.Trust.Accepts(receiverTarget, TrustFact.All);
                                if (!rule.Declared || trustAll)
                                    analysis.Assumptions.Add(new(method, pc, callee.Key,
                                        Clause: "trusted receiver contract for " + callee.Key)
                                    { Accepted = approvedSlot || world.AcceptedMarker(method) });
                                OutsideObject receiverInputs = default;
                                var inputsForSlot = new Lifetime[callee.Sig.ParameterTypes.Length + 1];
                                for (int k = inputsForSlot.Length - 1; k >= 0; k--)
                                {
                                    var input = PopValue();
                                    CheckOpen(input);
                                    Whole(input.Life);
                                    if (!input.Outside.Plain) receiverInputs = receiverInputs.Join(input.Outside);
                                    inputsForSlot[k] = input.Life;
                                }
                                analysis.Unchecked.UnionWith(rule.MissingBodies);
                                if (trustAll) analysis.Unchecked.UnionWith(rule.Bodies);
                                else if (rule.Bodies.Count != 0)
                                {
                                    bool returnedNormally = rule.MissingBodies.Count != 0;
                                    foreach (var bodyMethod in rule.Bodies)
                                    {
                                        var checkedBody = analysis.Receiver(bodyMethod, !rule.Declared, allocation, inputsForSlot, call, pc);
                                        if (checkedBody == null)
                                        {
                                            returnedNormally = true;
                                            continue;
                                        }
                                        AfterHelper(receiverInputs, checkedBody.Effects);
                                        returnedNormally |= checkedBody.Returns != Lifetime.None;
                                    }
                                    if (!returnedNormally) continue;
                                }
                                if (callee.Sig.ReturnType != "Void") values.Add(Lifetime.Outer);
                                break;
                            }
                            bool boundary = callee.Def is { } direct && world.Trust.Accepts(direct, TrustFact.All)
                                && !IsCtor(direct) && !TrustedContract(direct);
                            if (boundary && (callee.TypeArgs.Length != 0 || callee.Sig.ParameterTypes.Any(t => t.EndsWith('&'))
                                || callee.Sig.ReturnType != "Void" && !OpaqueValue(callee.Sig.ReturnType)))
                                throw Stop("unsupported ownership trust boundary for " + Short(callee.Key));
                            if (callee.MethodArgs.Length != 0 || !boundary && !DirectHelperBody(callee, allowRefs: true))
                                throw Stop("unmodelled call to " + Short(callee.Key));
                            int count = callee.Sig.ParameterTypes.Length + (callee.HasThis ? 1 : 0);
                            var helper = callee.RequireDefinition();
                            var permissions = OwnershipOf(helper);
                            bool singleSpan = count == 1 && permissions.ReturnsSpan;
                            var args = new Lifetime[count];
                            OutsideObject passed = default;
                            ulong passedMade = 0;
                            var references = new ScopeValue[count];
                            List<(int Parameter, int Slot)>? refOutputs = null;
                            for (int k = count - 1; k >= 0; k--)
                            {
                                if (permissions.TakesSlot(k))
                                {
                                    int variable = PopSlot();
                                    Load(variable);
                                    if (permissions.RequiresMutable(k)) (refOutputs ??= []).Add((k, variable));
                                }
                                var argumentValue = PopValue();
                                CheckOpen(argumentValue);
                                if (k < 64 && MadeHere(argumentValue)) passedMade |= 1UL << k;
                                if (!argumentValue.Outside.Plain) passed = passed.Join(argumentValue.Outside);
                                if (permissions.NeedsOwnedElements(k) && !argumentValue.OwnsElements)
                                    throw Stop("cannot establish [OwnedElements] for " + Short(callee.Key));
                                if (permissions.NeedsDefaultTable(k) && (argumentValue.Table & TableFacts.Default) == 0)
                                    throw Stop("cannot establish [DefaultComparer] for " + Short(callee.Key));
                                args[k] = argumentValue.Life;
                                references[k] = argumentValue;
                                if (permissions.TakesSpan(k))
                                {
                                    if (!origins.IsRange(args[k]))
                                        throw Stop(callee.HasThis && k == 0 || !ScalarRef(callee.Sig.ParameterTypes[k - (callee.HasThis ? 1 : 0)])
                                            ? "expected a tracked span argument" : "expected a tracked reference argument");
                                }
                                else if (origins.HasRange(args[k]))
                                    throw Stop("span arguments require [Borrowed], [BorrowedMut] or a supported scoped span helper");
                                if (!singleSpan) Whole(args[k]);
                                if ((args[k] & (Lifetime.Scope | Lifetime.ScopeAddress)) != 0)
                                    throw Stop("passing the active scope to a helper");
                            }
                            // A write can only end the views of a source it can
                            // name. An unmarked helper result has no such name.
                            for (int k = 0; k < count; k++)
                                if (permissions.Names(k) && ((args[k] & Origins) == 0 || (args[k] & Lifetime.Outer) != 0) &&
                                    MutableSource(callee, k))
                                    throw Stop("a borrowed result requires a tracked source for " + Short(callee.Key));
                            // Even an unchecked body can consume a declared owner.
                            // Keep the permission and alias checks at the call site.
                            ScopeCall summary;
                            if (boundary)
                            {
                                analysis.Assumptions.Add(new(method, pc, callee.Key,
                                    Clause: "effects and declared contracts of " + callee.Key)
                                    { RuntimeKind = "trustedBoundary", Accepted = true });
                                summary = new(helper, allocation, args, null, false, permissions) { Returns = Lifetime.Outer };
                            }
                            else summary = analysis.Invoke(helper, allocation, args, call, pc, made: passedMade);
                            if (singleSpan && !summary.SliceOnly) Whole(args[0]);
                            for (int k = 0; k < count; k++)
                            {
                                if (permissions.TakesSpan(k) && !summary.SliceOnly)
                                    UseSpan(args[k], permissions.RequiresMutable(k));
                                bool move = permissions.RequiresOwner(k);
                                if (!move && !permissions.RequiresMutable(k)) continue;
                                // An inferred write needs no more than a direct one,
                                // which an untracked object always allows.
                                bool inferred = !permissions.Checked;
                                if (inferred && (args[k] & (Origins | Lifetime.Shared)) == 0) continue;
                                if (permissions.TakesSpan(k)) RequireWritableSpan(args[k]);
                                if (!move && !references[k].Reserved) RequireWritableReference(args[k]);
                                bool replace = permissions.TakesSlot(k);
                                if (replace && !contract.AllowsExclusive(args[k], move: true))
                                    throw Escape("[BorrowedMut] ref requires a live owner");
                                if (!references[k].Reserved && !contract.AllowsExclusive(args[k], move))
                                    throw Escape(move ? "transfer requires an owned reference"
                                        : inferred && (args[k] & Lifetime.Shared) != 0
                                            ? "write through a shared borrow by " + Short(callee.Key)
                                            : "mutable borrow requires exclusive access");
                                for (int j = 0; j < count; j++)
                                    if (j != k && origins.MayAlias(args[j], args[k]))
                                        throw Escape(move ? "possible alias in an ownership transfer"
                                            : "possible alias in a mutable borrow");
                                // Even a read-only implementation may use its
                                // permission to write under the declared contract.
                                if (references[k].Reserved) EndOtherViews(references[k]);
                                else if (!summary.SliceOnly) Invalidate(origins.Expand(args[k]), move, replace);
                            }
                            var reached = AfterHelper(passed, summary.Effects);
                            if (refOutputs != null && unwindsAfter)
                            {
                                // The contract restores ownership only on normal return.
                                Unwind(pc, active, values);
                                unwindsAfter = false;
                            }
                            if (summary.Returns == Lifetime.None) continue; // wait for a normal return
                            if (refOutputs != null)
                                foreach (var (parameter, variable) in refOutputs)
                                {
                                    var root = origins.Replacement(pc, parameter);
                                    if (iteration != null) repeatedSites |= root;
                                    // A ref object can replace a primitive array with a reference array.
                                    // Only the declared slot type still constrains the new owner.
                                    string slotType = callee.Sig.ParameterTypes[parameter - (callee.HasThis ? 1 : 0)];
                                    Assign(variable, new ScopeValue(root | Lifetime.Direct,
                                        ScalarArray: PrimitiveArray(slotType[..^1]), Outside: reached));
                                }
                            var tableFacts = summary.ReturnedTable;
                            if (permissions.ReturnsSpan)
                            {
                                Lifetime view = Lifetime.None;
                                foreach (var range in summary.ReturnedRanges)
                                    view |= BorrowRange(CallerLifetime(range.Root, args),
                                        range.Start, range.Count, readOnly: !permissions.ReturnsLoan);
                                if (view == Lifetime.None) throw Stop("missing span return provenance");
                                values.Add(Fresh(view));
                            }
                            else if (permissions.ReturnsOwner)
                                values.Add(new ScopeValue(OwnerAtSite(summary.Returns), Table: tableFacts,
                                    OwnsElements: summary.ReturnsOwnedElements, ScalarArray: PrimitiveArray(callee.Sig.ReturnType)));
                            else if (callee.Sig.ReturnType != "Void")
                            {
                                var result = CallerLifetime(summary.Returns, args);
                                values.Add(Fresh(permissions.ReturnsLoan ? ProjectLoan(result) : result) with
                                {
                                    Table = tableFacts, OwnsElements = summary.ReturnsOwnedElements,
                                    ScalarArray = PrimitiveArray(callee.Sig.ReturnType),
                                    Outside = result == Lifetime.Outer && callee.Sig.ReturnType != "String" &&
                                        !PlainArray(callee.Sig.ReturnType) && !PrimitiveRules.Scalar(callee.Sig.ReturnType) ? reached : default
                                });
                            }
                            break;
                    }
                    break;
                case ILOpCode.Leave or ILOpCode.Leave_s when general:
                    LeaveTo(pc, i.Target, active, values.GetRange(0, slots));
                    continue;
                case ILOpCode.Leave: case ILOpCode.Leave_s:
                    // Run the finally of each block this leaves, the inner ones
                    // first, on the state of this exit alone.
                    var exits = opens.Values.Select(b => (b.Start, b.End, Cleanup: (CleanupBlock?)null, Scope: true))
                        .Concat(cleanups.Select(b => (b.Start, b.End, Cleanup: (CleanupBlock?)b, Scope: false)))
                        .Concat(collectionLoops.Select(b => (b.Start, b.End, Cleanup: (CleanupBlock?)null, Scope: false)))
                        .Where(b => pc >= b.Start && pc < b.End && (i.Target < b.Start || i.Target >= b.End))
                        .OrderByDescending(b => b.Start).ThenBy(b => b.End).ToArray();
                    if (exits.Length == 0) throw Stop("unstructured scope exit");
                    values.RemoveRange(slots, values.Count - slots);
                    var inside = scope;
                    foreach (var exit in exits)
                    {
                        if (exit.Cleanup != null)
                            Dispose(exit.Cleanup, inside == null ? call.Ambient : Lifetime.Row);
                        if (!exit.Scope) continue;
                        inside = null;
                        for (int k = 0; k < slots; k++)
                            if ((values[k].Life & (Lifetime.Row | Lifetime.Scope | Lifetime.ScopeAddress)) != 0)
                                values[k] = Lifetime.Expired;
                    }
                    if (opens.Values.FirstOrDefault(b => i.Target >= b.Start && i.Target < b.End) != inside)
                        throw Stop("unstructured scope exit");
                    Merge(i.Target, values);
                    continue;
                case >= ILOpCode.Br_s and <= ILOpCode.Blt_un:
                    if (i.Code is ILOpCode.Brtrue or ILOpCode.Brtrue_s or ILOpCode.Brfalse or ILOpCode.Brfalse_s &&
                        values.Count > slots)
                    {
                        bool onNull = i.Code is ILOpCode.Brfalse or ILOpCode.Brfalse_s;
                        var tested = PopRaw();
                        // Known on every path here, so only one side can run.
                        if (tested.Null || tested.True)
                        {
                            Next(tested.Null == onNull ? i.Target : i.End);
                            continue;
                        }
                        // Which variable or copy the branch tells about, and on
                        // which side it is not null.
                        int source = tested.Test != 0 ? Math.Abs(tested.Test) - 1 : targets.Contains(pc) ? -1
                            : preceding[pc].Code == ILOpCode.Dup ? values.Count - 1 : LoadedSlot(pc);
                        bool presentAtEnd = onNull == (tested.Test >= 0);
                        void Present() { if (source >= 0) values[source] = values[source] with { MaybeNull = false }; }
                        if (presentAtEnd)
                        {
                            Next(i.Target);
                            Present();
                            Next(i.End);
                        }
                        else
                        {
                            Next(i.End);
                            Present();
                            Next(i.Target);
                        }
                        continue;
                    }
                    for (int n = StackEffect(i.Code).Pops; n > 0; n--) Pop();
                    Next(i.Target);
                    if (i.Code is ILOpCode.Br or ILOpCode.Br_s) continue;
                    break;
                case ILOpCode.Ret:
                    if (call.BuilderBody && (targets.Contains(pc) ||
                        preceding[pc].Call is not (TemporaryReturn or TemporaryText or TemporaryZero)))
                        throw Stop("unrecognized temporary callback result");
                    if (scope != null) throw Stop("return without disposal");
                    var output = sig.ReturnType == "Void" ? new ScopeValue(Lifetime.Outer) : PopValue();
                    CheckOpen(output);
                    if (output.Window != null) throw Escape("borrow escapes its iteration through the return value");
                    var returned = output.Life;
                    call.Effects = call.Effects with
                    {
                        ReturnsKnown = call.Effects.ReturnsKnown || output.Outside.Known,
                        ReturnsShared = call.Effects.ReturnsShared || output.Outside.Shared,
                        ReturnsOpen = call.Effects.ReturnsOpen || output.Outside.Open
                    };
                    if (contract.ReturnsSpan)
                    {
                        returned = origins.ExportRanges(returned, contract.ReturnsLoan, call.ReturnedRanges);
                        if (returned == Lifetime.None) throw Stop("expected a tracked span on every return path");
                    }
                    else if (origins.HasRange(returned))
                        throw Escape("return of an array view without a matching borrow contract");
                    Whole(returned);
                    returned = origins.ToRoots(returned);
                    if ((contract.ReferenceSlots & contract.Mutable) != 0)
                    {
                        var outputs = returned;
                        for (int k = 0; k < argumentTypes.Length; k++)
                        {
                            if (!contract.TakesSlot(k) || !contract.RequiresMutable(k)) continue;
                            var refOwner = values[locals + k].Strict.Life;
                            if (!contract.AllowsExclusive(refOwner, move: true))
                                throw Escape("[BorrowedMut] ref requires a live owner on every normal return");
                            Whole(refOwner);
                            if (origins.MayAlias(refOwner, outputs))
                                throw Escape("possible alias between a ref owner and another output");
                            outputs |= refOwner;
                        }
                    }
                    if ((returned & Lifetime.Row) != 0 && call.Ambient != Lifetime.Row)
                        throw Escape("possible arena escape through the return value");
                    if (contract.ReturnsOwner)
                    {
                        if (!contract.AllowsExclusive(returned, move: true))
                            throw Escape("[return: Owned] requires a live owner on every path");
                    }
                    else if (contract.Returns != 0)
                    {
                        if (!OwnershipRules.WithinBorrowSources((ulong)returned, (ulong)contract.Returns))
                            throw Escape(contract.ReturnsLoan ? "return outside declared [BorrowedMutFrom] sources"
                                : "return outside declared [BorrowedFrom] sources");
                        if (contract.ReturnsLoan && !contract.AllowsExclusive(returned, move: false))
                            throw Escape("[BorrowedMutFrom] requires an exclusive result");
                        returned = (returned & (Origins | Lifetime.Row)) |
                            (contract.ReturnsLoan ? Lifetime.Loan : Lifetime.Shared);
                    }
                    else if (sig.ReturnType == "String" && world.ReceiverBodies.Contains(method))
                        // A string result cannot grant access to mutable receiver state.
                        returned = Lifetime.Outer | (returned & Lifetime.Row);
                    else if (contract != default && (returned & Origins) != 0)
                        throw Escape("return of a tracked reference without [BorrowedFrom]");
                    call.ReturnsOwnedElements &= output.OwnsElements;
                    call.ReturnedTable = (TableFacts)OwnershipRules.MeetTableFacts(
                        (int)call.ReturnedTable, (int)output.Table, returning: true);
                    returns |= returned;
                    continue;
                default: throw Stop("unsupported instruction " + i.Code);
            }
            Next(i.End);
        }
        return returns;
    }
}
