using System.Reflection.Metadata;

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
        return IndexScans(f) ?? MergeLoops(f, args) ?? DedupLoops(f, args);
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

    sealed class LoopFacts(Proof proof, Frame frame, State entry, State head, int pc, string? check)
    {
        public State Entry => entry;
        public State Head => head;
        public bool Assuming => check == null;

        public void Add(Cond fact)
        {
            if (check != null) proof.Oblige(head, fact, "inferred " + check, frame.Method, pc);
            head.Path = proof._s.And(head.Path, fact);
        }

        public Cond All(Val lo, Val hi, Func<Val, Cond> body) =>
            proof.Quantify(lo, hi, head, frame, false, false, (k, _) => body(k));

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
