using System.Collections.Immutable;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    public HashSet<MethodRef>? RecursivePeers { get; init; }
    readonly HashSet<MethodRef> _explicitMeasures = new();
    readonly HashSet<(MethodRef, int)> _tailJumps = new();

    // An edge a -> b is recursive exactly when b can reach a. Self calls
    // are already checked on the first pass, including calls via helpers.
    public static HashSet<MethodRef> RecursiveCallees(Dictionary<MethodRef, HashSet<MethodRef>> graph, MethodRef a)
    {
        bool ReachesCaller(MethodRef b)
        {
            var seen = new HashSet<MethodRef>();
            var pending = new Stack<MethodRef>();
            pending.Push(b);
            while (pending.TryPop(out var current))
            {
                if (current == a) return true;
                if (seen.Add(current) && graph.TryGetValue(current, out var next))
                    foreach (var target in next) pending.Push(target);
            }
            return false;
        }
        return graph[a].Where(b => b != a && ReachesCaller(b)).ToHashSet();
    }

    bool Recursive(MethodRef method) => method == _self || RecursivePeers?.Contains(method) == true;
    string StepName(MethodRef method) => method == _self ? "calls itself" : "recursively calls " + Short(method.Key);

    // Always select the same parameter, independently of the call path.
    // Keep the existing list and framed snapshot rules ahead of strings.
    void SequenceMeasure(Frame f, Val[] args, Cond path)
    {
        if (_explicitMeasures.Contains(f.Method)) return;
        int i = Array.FindIndex(f.ArgSlots, slot => slot.Kind == 'l');
        Val length;
        string kind;
        if (i >= 0)
        {
            if (!f.Method.M.IsFSharp || i != Array.FindLastIndex(f.ArgSlots, slot => slot.Kind == 'l')
                || args[i].List is not { Keep: null } list) return;
            length = list.Length;
            kind = "list length";
        }
        else
        {
            if (_framedMethods.Contains(f.Method)) return;
            i = Array.FindIndex(f.ArgSlots, slot => slot.Kind == 't');
            if (i < 0 || i != Array.FindLastIndex(f.ArgSlots, slot => slot.Kind == 't')
                || args[i].Span is not { ElemBytes: 2 } text) return;
            length = text.Length;
            kind = "string length";
        }
        Measure(_s.Resize(length, 64, true), _s.And(path, _s.Not(Smt.NullOf(args[i]))),
            f.Pass ?? throw new Unsupported("missing induction context"), f.Method, kind);
    }

    // A framed operation often states its balance using a single snapshot.
    // Use that same expression on entry and at every recursive call. Select
    // by IL site, never by the path or by which value happens to decrease.
    void OldValueMeasure(Frame f, int pc, string[] types, Val value, Cond path, Pass pass)
    {
        if (!Recursive(f.Method) || !_framedMethods.Contains(f.Method) || _explicitMeasures.Contains(f.Method)
            || pass.Interface != null || f.ArgSlots.Any(slot => slot.Kind == 'l')
            || types is not ["Int32" or "Int64"] || value.Number != NumberKind.Bits
            || pc >= Contracts(f.Method).BlockEnd)
            return;
        var sites = ContractParts(f.Method).After.Where(site => site.OldAt >= 0);
        if (sites.Select(site => site.OldAt).SequenceEqual([pc]))
            Measure(_s.Resize(value, 64, true), path, pass, f.Method, "Contract.OldValue measure");
    }

    // Optimized F# updates its parameters and branches to the start.
    // Re-entering the contract there as a fresh call is valid only when
    // locals cannot carry state into the next iteration. A local read
    // must follow a store on every path through this invocation.
    bool TailJump(MethodRef method, int pc)
    {
        var m = method.M;
        var md = m.R.GetMethodDefinition(method.H);
        if (!m.IsFSharp || (md.Attributes & MethodAttributes.Static) == 0 || _loopMethods.Contains(method)
            || md.GetGenericParameters().Count != 0)
            return false;
        var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
        if (body.ExceptionRegions.Length != 0) return false;
        var il = body.GetILReader();
        if (AddressTaken(il).Count != 0) return false;
        var code = Instructions(new Frame { Method = method, Il = il }, annotated: false);
        if (code == null) return false;
        // The entry is a fresh invocation. Other edges must go forward,
        // so all predecessors are known when we reach a join.
        var incoming = new Dictionary<int, ImmutableHashSet<int>>();
        ImmutableHashSet<int>? defined = ImmutableHashSet<int>.Empty;
        foreach (var x in code)
        {
            if (incoming.Remove(x.Pc, out var from))
                defined = defined == null ? from : defined.Intersect(from);
            if (defined == null) continue;
            if (x.LoadsLocal && !defined.Contains(x.Local)) return false;
            if (x.StoresLocal) defined = defined.Add(x.Local);
            if (x.Code.IsBranch() && x.Target != 0)
            {
                if (x.Target <= x.Pc) return false;
                incoming[x.Target] = incoming.TryGetValue(x.Target, out var other) ? other.Intersect(defined) : defined;
            }
            if (x.Code is ILOpCode.Br or ILOpCode.Br_s or ILOpCode.Ret or ILOpCode.Throw) defined = null;
        }
        if (incoming.Count != 0) return false;
        _tailJumps.Add((method, pc));
        return true;
    }

    // For a pure list -> int helper without a contract, try the conjecture
    // result = length. Prove it separately on a fresh, arbitrary list.
    // No caller assumption participates, and a failed conjecture never
    // becomes a proof failure or a fact in the caller.
    readonly Dictionary<(MethodRef, string), bool> _lengthProofs = new();
    Val? _inductionLength;

    bool TryLengthProof(Callee c, Val[] args, string[] types, State st, Frame f, int pc, [System.Diagnostics.CodeAnalysis.NotNullWhen(true)] out Val? result)
    {
        result = null;
        if (args.Length != 1 || args[0]?.List is not { Keep: null } list || c.HasThis
            || c.Sig.ReturnType != "Int32" || c.Def is not { M.IsFSharp: true } fn) return false;
        string type = Subst(c.Sig.ParameterTypes[0], types);
        if (!type.StartsWith(ListType + "<", StringComparison.Ordinal)) return false;
        if (_inductionLength != null)
        {
            if (fn != _self || !types.SequenceEqual(f.TypeArgs))
                throw new Unsupported("a different instantiation in a list induction");
            Oblige(st, _s.Compare("bvult", list.Length, _inductionLength), "list length does not decrease", f.Method, pc);
        }
        else
        {
            if (!_lengthProofs.TryGetValue((fn, type), out bool proved))
            {
                var proof = new Proof(world, nativeWidth) { _execution = (fn, _solver) };
                try { proved = proof.ProveLength(fn, type, types); }
                catch (Unsupported) { proved = false; }
                _lengthProofs[(fn, type)] = proved;
            }
            if (!proved) return false;
        }
        NumericGuard(st, _s.Not(Smt.NullOf(args[0])), "reads a null list", f, pc);
        result = list.Length;
        return true;
    }

    bool ProveLength(MethodRef fn, string type, string[] types)
    {
        var m = fn.M;
        var md = m.R.GetMethodDefinition(fn.H);
        if (md.RelativeVirtualAddress == 0 || types.Length > 1
            || types.Length == 1 && type != ListType + "<" + types[0] + ">") return false;
        var il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
        var code = Instructions(new Frame { Method = fn, Il = il }, annotated: false);
        if (code == null) return false;
        bool recursive = false;
        foreach (var x in code)
        {
            if (x.Code is ILOpCode.Call or ILOpCode.Callvirt)
            {
                var call = world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
                if (call.Def == fn) recursive = true;
                else if (call.ReferencedAssembly != "FSharp.Core" || Short(call.Key) is not
                    (ListType + "::get_TailOrNull" or ListType + "::get_Tail" or ListType + "::get_HeadOrDefault"
                    or ListType + "::get_Head" or ListType + "::get_IsEmpty")) return false;
            }
            else if (x.Code.IsBranch())
            {
                if (x.Target <= x.Pc) return false;
            }
            else if (!(x.Argument == 0 || x.LoadsLocal || x.StoresLocal || IlRules.InductionInstruction((int)x.Code))) return false;
        }
        if (!recursive) return false;
        _s.JoinCollections = JoinCollections;
        var xs = SymbolicList(SlotOf(type), "induction", input: false, required: true);
        _inductionLength = xs.List!.Length;
        var returns = Run(fn, [xs], types, Cond.True, ImmutableDictionary<int, string>.Empty);
        Cond fails = Cond.False;
        foreach (var o in _obligations)
            fails = _s.Or(fails, _s.And(o.Path, _s.Not(o.Prop)));
        Cond covered = Cond.False;
        foreach (var r in returns)
        {
            covered = _s.Or(covered, r.Path);
            fails = _s.Or(fails, _s.And(r.Path, _s.Not(_s.Compare("=", r.RequireValue(), _inductionLength))));
        }
        return Answer(_s.Or(fails, _s.Not(covered))) == "unsat";
    }
}
