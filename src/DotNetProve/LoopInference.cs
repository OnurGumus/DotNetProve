using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // An inferred header uses the entry jump as the end of the (empty)
    // annotation block. Generate returns the candidate decreasing measure.
    // ProveLoop runs the original body and checks both induction steps.
    sealed record Inference(Func<LoopFacts, Val> Generate, int? Destination = null, Func<State, bool>? Applicable = null,
        int? DictionaryDestination = null);

    Dictionary<int, Loop>? InferLoops(Frame f, Val[] args)
    {
        if (!ProofRules.LoopContext(0, _quiet, _constructing, _indices.Count, !_cctorOf.IsNil)) return null;
        return IndexScans(f) ?? MergeLoops(f, args) ?? DedupLoops(f, args) ?? ArrayScans(f, args);
    }

    HashSet<(MethodRef Method, int Pc, string? What)>? _inferredFailureSites;

    // A model at an arbitrary header can contain unreachable values.
    // Retry the same sites from entry, using the short loop prefix also used
    // for mutation checks. Only a failure can replace the original result.
    public (Proof Proof, string Result)? ConfirmInferredFailure(Func<Proof, string> run)
    {
        if (_inferredFailureSites == null || _nestedLoops || _machine != null || Found.Count != 0) return null;
        var prefix = new Proof(world, nativeWidth)
        {
            AliasCase = AliasCase, RecursivePeers = RecursivePeers, _loopPrefixSites = _inferredFailureSites
        };
        try
        {
            string result = run(prefix);
            if (prefix.Refuted && prefix.Found.All(f => f.Answer == "sat" && !f.UnderInvariant))
                return (prefix, result);
        }
        catch (Exception e) when (e is Unsupported or PossibleEscape) { }
        return null;
    }

    // Derive loop boundaries and the entire write set before proposing
    // invariants. Only local assignments may change state in this subset.
    static (Loop Loop, int Test, int Back)? ReadOnlyScan(List<Instruction> code)
    {
        int b = code.FindIndex(x => x.Target >= 0 && x.Target <= x.Pc);
        if (b < 0) return null;
        int h = code.FindIndex(x => x.Pc == code[b].Target);
        if (h < 1 || code[h - 1].Code is not (Br or Br_s)) return null;
        int t = code.FindIndex(x => x.Pc == code[h - 1].Target);
        if (t <= h || t >= b || !code[t].LoadsLocal) return null;
        var loop = new Loop(code[h].Pc, code[h - 1], code[t].Pc, code[b].End, -1);
        if (code.Any(x => x.Code.IsBranch() &&
            (x != code[b] && x.Target <= x.Pc ||
             (x.Pc < loop.Header || x.Pc >= loop.Exit) &&
             ControlFlow.EntersLoop(x.Target, loop.Header, loop.Test, loop.Exit)))) return null;

        // Test branches may short circuit to the exit, but only the
        // final back edge enters the body. No test may update a slot.
        for (int i = h; i < b; i++)
        {
            var x = code[i];
            if (x.StoresLocal)
            {
                if (i >= t) return null;
                loop.Modified.Add((false, x.Local));
            }
            else if (x.Code.IsBranch())
            {
                if (i >= t ? x.Target != loop.Exit :
                    x.Target > loop.Test || !code.Any(j => j.Pc == x.Target)) return null;
            }
            else if (!x.LoadsLocal && x.Argument < 0 && IntLiteral(x) == null &&
                x.Code is not (Ldelem_i4 or Add or Sub or Add_ovf or Sub_ovf or Div or Shr or Ret
                    or Ldlen or Conv_i4 or Dup or And or Or or Xor)) return null;
        }
        if (!loop.Modified.Contains((false, code[t].Local))) return null;
        loop.Body.AddRange(code.GetRange(h, t - h));
        return (loop, t, b);
    }

    List<Instruction>? ScanInstructions(Frame f, Val[] args)
    {
        if (f.LocalSlots.Length == 0 || f.LocalRegion.Any(r => r >= 0) || f.ArgRegion.Any(r => r >= 0) ||
            !args.Any(a => a.Span is { ElemBytes: 4, Length.K: null })) return null;
        return Instructions(f, annotated: false);
    }

    bool WritesOnlyInt32Locals(Frame f, Loop loop) =>
        loop.Modified.All(x => !x.Arg && (uint)x.Slot < f.LocalSlots.Length &&
            f.LocalSlots[x.Slot] == ScalarSlot("Int32"));

    Dictionary<int, Loop>? ArrayScans(Frame f, Val[] args)
    {
        if (ScanInstructions(f, args) is not { } code) return null;
        if (ReadOnlyScan(code) is not { } scan) return PairScans(f, code) ?? WindowScans(f, code);
        var (loop, t, b) = scan;
        if (!WritesOnlyInt32Locals(f, loop)) return null;
        var candidate = OrderInference(f, loop, code, t, b) ?? ScanPredicate(f, loop, code, t, b);
        if (candidate == null) return null;

        return new() { [loop.Cut] = InferReadOnly(loop, candidate) };
    }

    readonly HashSet<(MethodRef Method, int Pc)> _inferredOrderMeasures = new();

    Loop InferReadOnly(Loop loop, Inference candidate)
    {
        Val Generate(LoopFacts facts)
        {
            // Preserve the dependency on the arbitrary head. A short
            // retry starts at entry and never assumes the candidate.
            if (_loopPrefixSites != null) return Smt.Const(0, 64);
            if (facts.Assuming)
            {
                _inferredOrderMeasures.Add((facts.Method, loop.Measure.Pc));
                foreach (var (_, slot) in loop.Modified)
                    _inferredOrderState.Add(facts.Head.Locals[slot].Smt);
            }
            return candidate.Generate(facts);
        }
        return loop with { Inferred = candidate with { Generate = Generate } };
    }

    // No calls, address-taking, hidden stores or extra back edges. All
    // assigned scalar slots must be forgotten at the arbitrary loop head.
    static bool ArrayLoopBody(List<Instruction> body, int test)
    {
        foreach (var x in body)
        {
            if (x.Code.IsBranch())
            {
                if (x.Target <= x.Pc || x.Target > test) return false;
            }
            else if (!x.LoadsLocal && !x.StoresLocal && x.Argument < 0 &&
                x.Code is not (ILOpCode.Dup or ILOpCode.Ldelem_i4 or ILOpCode.Stelem_i4 or
                    ILOpCode.Add or ILOpCode.Add_ovf or ILOpCode.Sub or ILOpCode.Sub_ovf or
                    ILOpCode.Ldc_i4_0 or ILOpCode.Ldc_i4_1)) return false;
        }
        return true;
    }

    sealed class LoopFacts(Proof proof, Frame frame, State entry, State head, int pc, string? check, Val[]? beforeStep)
    {
        public MethodRef Method => frame.Method;
        public State Entry => entry;
        public State Head => head;
        public bool Assuming => check == null;
        public Val[]? BeforeStep => beforeStep;

        public void Add(Cond fact)
        {
            if (check != null) proof.Oblige(head, fact, "inferred " + check, frame.Method, pc);
            head.Path = proof._s.And(head.Path, fact);
        }

        public Cond All(Val lo, Val hi, Func<Val, Cond> body) =>
            proof.Quantify(lo, hi, head, frame, false, false, (k, _) => body(k));

        public Cond Any(Val lo, Val hi, Func<Val, Cond> body) =>
            proof.Quantify(lo, hi, head, frame, true, false, (k, _) => body(k));

        // Prove that a predicate holds before lo and fails from hi to the
        // end. A direct universal check after a large jump would require
        // arbitrarily many instances of the caller's adjacent comparisons.
        // Instead prove each nonempty range's base case and the step from
        // k to k-1 (equivalently, from not P(k-1) to not P(k)). Induction
        // over the finite array then gives both ranges at the abstract head.
        public void Partition(Val lo, Val hi, Val length, Func<Val, Cond> predicate)
        {
            var s = proof._s;
            Val one = Smt.Const(1, 32);
            Val Prev(Val k) => s.Binary("bvsub", k, one);
            Add(s.Compare("bvule", lo, hi));
            Add(s.Compare("bvule", hi, length));
            Add(s.Or(s.Not(s.NonZero(lo)), predicate(Prev(lo))));
            Add(s.Or(s.Compare("=", hi, length), s.Not(predicate(hi))));
            if (Assuming)
            {
                Add(All(Smt.Const(0, 32), lo, predicate));
                Add(All(hi, length, k => s.Not(predicate(k))));
            }
            else
                Add(All(one, length, k => s.Or(s.Not(predicate(k)), predicate(Prev(k)))));
        }

        // Symbolic reads inside guarded formulas supply the same candidate
        // indices as ordinary array loads in explicit invariants.
        public Val At(State state, SpanV array, Val k)
        {
            if (proof._indices.Count == 0) proof._s.NoteAccess(k.Smt);
            else proof._predicateIndices.Add(k.Smt);
            return proof.ElementOf(state, array, k);
        }
    }
}
