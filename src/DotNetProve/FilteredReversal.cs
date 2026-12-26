using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    bool _hasFilteredReversal;

    // Opposite prefix and suffix observations suggest a two-ended scan.
    // The actual branches, tests and stores still have to preserve all
    // proposed facts. No assumption about the helper's predicate is needed.
    Dictionary<int, Loop>? FilteredReversal(Frame f, Val[] args)
    {
        if (_prefixHits is not { } before || _suffixHits is not { } after || before.Counts != after.Counts ||
            Bound != null || !args.Any(a => a.Span == before.Counts.Text) ||
            f.LocalRegion.Any(r => r >= 0) || f.ArgRegion.Any(r => r >= 0) ||
            Instructions(f, true, forwardSwitches: true) is not { } code || code.Any(x => x.SwitchTargets != null))
            return null;

        bool Step(Instruction x) => x.Code is Stelem_i2 or Ldstr ||
            x.Code is ILOpCode.Call or Callvirt && (x.Call is "System.String::get_Chars(Int32)Char"
                or "System.String::Contains(Char)Boolean" ||
                x.Code == ILOpCode.Call && world.Resolve(f.Method.M, MetadataTokens.EntityHandle(x.Operand)).Def is { } target &&
                !WritesMemory(target));
        if (ReadOnlyScan(code, Step) is not { } scan) return null;
        var (loop, t, b) = scan;
        if (b != t + 2 || code[b].Code is not (Blt or Blt_s) || !code[t + 1].LoadsLocal ||
            loop.Modified.Count != 2 || !WritesOnlyInt32Locals(f, loop) ||
            !loop.Modified.Contains((false, code[t + 1].Local)) || !loop.Body.Any(x => x.Code == Stelem_i2) ||
            loop.Body.FirstOrDefault(x => x.LoadsLocal && f.LocalSlots[x.Local] is { Type: "array", Elem: "Char" })
                is not { } buffer) return null;
        bool Applicable(State st) => WholeArray(st.Locals[buffer.Local]) != null &&
            MemoryVersion(st.Mem, before.Counts.Text.Mem) == before.Counts.Memory;
        Val Generate(LoopFacts facts) =>
            ReversalFacts(facts, before, after, code[t].Local, code[t + 1].Local, buffer.Local);
        _hasFilteredReversal = true;
        return new() { [loop.Cut] = InferReadOnly(loop, new(Generate, buffer.Local, Applicable, LocalDestination: true)) };
    }

    Val ReversalFacts(LoopFacts facts, CharacterObservation before, CharacterObservation after, int lo, int hi, int destination)
    {
        var head = facts.Head;
        var counts = before.Counts;
        var text = counts.Text;
        var buffer = head.Locals[destination].Span!;
        Val Add(Val a, Val b) => _s.Binary("bvadd", a, b);
        Cond Eq(Val a, Val b) => _s.Compare("=", a, b);
        Cond Le(Val a, Val b) => _s.Compare("bvule", a, b);
        Cond Lt(Val a, Val b) => _s.Compare("bvult", a, b);
        void When(Cond guard, Cond claim) => facts.Add(_s.Or(_s.Not(guard), claim));
        Val At(Val k) => facts.At(facts.Entry, text, k);
        Val P(Val k) => CharacterPrefix(facts.Entry, counts, k);
        Val left = head.Locals[lo], right = head.Locals[hi], end = Add(right, OneIndex);
        Val i = before.Boundary, j = _s.Binary("bvsub", after.Boundary, OneIndex);
        Val n = text.Length;
        facts.Add(Le(left, end));
        facts.Add(Le(end, n));
        facts.Add(Eq(buffer.Length, n));
        facts.Add(Lt(i, n));
        facts.Add(Lt(j, n));

        // Instantiate only identities of the immutable input count. Monotonicity
        // distinguishes two occurrences even if they hold the same character.
        if (facts.Assuming)
        {
            foreach (Val k in new[] { left, right, i, j })
                When(Lt(k, n), Eq(P(Add(k, OneIndex)), Add(P(k), counts.Weight(At(k)))));
            facts.Add(Eq(Add(P(after.Boundary), after.Count), P(n)));
            foreach (Val k in new[] { i, j })
            {
                When(Lt(left, k), Le(P(Add(left, OneIndex)), P(k)));
                When(_s.And(Lt(k, right), Lt(right, n)), Le(P(Add(k, OneIndex)), P(right)));
            }
        }

        // Equal numbers have been consumed at both ends. A matched pair
        // is either still inside together, or its output is already final.
        facts.Add(Eq(Add(P(left), P(end)), P(n)));
        Cond Inside(Val k) => _s.And(Le(left, k), Lt(k, end));
        Cond hit = _s.NonZero(counts.Weight(At(i)));
        Cond pair = _s.And(hit, _s.And(_s.NonZero(counts.Weight(At(j))), Eq(before.Count, after.Count)));
        Val result = facts.At(head, buffer, i);
        When(_s.Or(_s.Not(hit), Inside(i)), Eq(result, At(i)));
        When(pair, Eq(_s.FromCond(Inside(i)), _s.FromCond(Inside(j))));
        When(_s.And(pair, _s.Not(Inside(i))), Eq(result, At(j)));
        return _s.Resize(_s.Binary("bvsub", end, left), 64, false);
    }
}
