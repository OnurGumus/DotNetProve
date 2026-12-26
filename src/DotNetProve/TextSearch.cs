using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    (MethodRef Method, Val Bound)? _searchBound;

    // Only try a lower bound for a proof returning Search(...) >= d or
    // Search(...).Length >= d. A lambda can move d into a closure field.
    // If the field is ambiguous, leave the inference to a written invariant.
    (MethodRef, Val)? SearchBound(Frame f, Val[] args)
    {
        if (Instructions(f, false, forwardSwitches: true) is not
            [.., { Code: Clt }, { Code: Ldc_i4_0 }, { Code: Ceq }, { Code: Ret }] code) return null;
        int at = code.Count - 5;
        if (at < 1) return null;
        int arg = code[at].Argument;
        if (code[at].Code == Ldfld && code[at - 1].LoadsLocal)
        {
            int field = code[at].Operand;
            int store = code.FindIndex(x => x.Code == Stfld && x.Operand == field);
            if (store < 2 || !code[store - 2].LoadsLocal || code[store - 2].Local != code[at - 1].Local ||
                code.FindLastIndex(x => x.Code == Stfld && x.Operand == field) != store) return null;
            arg = code[store - 1].Argument;
            at--;
        }
        if (arg < 0 || f.ArgSlots[arg] != ScalarSlot("Int32")) return null;
        while (--at >= 0 && code[at].Code is ILOpCode.Call or Callvirt)
        {
            var call = world.Resolve(f.Method.M, MetadataTokens.EntityHandle(code[at].Operand));
            if (call.Key != "System.String::get_Length()Int32")
                return call.Def is { } method ? (method, args[arg]) : null;
        }
        return null;
    }

    bool _hasTextSearch;

    // An early return leaves a useful fact on the continuing path. Replay
    // the read-only comparison at k, including branches in its operands.
    // Quantify checks the safety of those reads on the processed prefix.
    Val ContinuedPrefix(Frame f, Loop loop, LoopFacts facts, int i, Val length, int reject, int advance)
    {
        var head = facts.Head;
        Val index = head.Locals[i];
        Val remaining = CounterFacts(facts, index, length, -1);
        if (facts.Assuming) _s.NoteAccess(index.Smt);
        facts.Add(Quantify(ZeroIndex, index, head, f, false, false, (k, range) =>
        {
            var first = head.Fork(loop.Header, range);
            first.Locals[i] = k;
            var work = new Stack<State>();
            work.Push(first);
            Cond continued = Cond.False;
            int steps = 0;
            while (work.TryPop(out var path))
            {
                if (path.Pc == reject) continue;
                if (path.Pc == advance)
                    continued = _s.Or(continued, path.Path);
                else
                {
                    if (++steps > 256 || path.Pc >= reject)
                        throw new Unsupported("expected a read-only comparison before an early return");
                    Step(f.Method.M, f, path, work.Push, []);
                }
            }
            return continued;
        }));
        return remaining;
    }

    Dictionary<int, Loop>? TextSearch(Frame f, Val[] args)
    {
        if (Bound != null || f.LocalSlots.Length == 0 || !f.ArgSlots.Any(x => x.Kind == 't') ||
            f.LocalRegion.Any(r => r >= 0) || f.ArgRegion.Any(r => r >= 0) ||
            Instructions(f, true, forwardSwitches: true) is not { } code || code.Any(x => x.SwitchTargets != null)) return null;

        bool TextRead(Instruction x) => x.Code is ILOpCode.Call or Callvirt &&
            x.Call is "System.String::get_Length()Int32" or "System.String::get_Chars(Int32)Char" &&
            PureAnnotation(f.Method.M, x);

        bool SearchStep(Instruction x) => x.Code == Rem || TextRead(x) ||
            x.Code is ILOpCode.Call or Callvirt && (x.Call == "System.String::Substring(Int32,Int32)String" ||
                x.Code == ILOpCode.Call && world.Resolve(f.Method.M, MetadataTokens.EntityHandle(x.Operand)).Def is { } target &&
                !WritesMemory(target));

        if (ReadOnlyScan(code, SearchStep) is not { } scan) return null;
        var (loop, t, b) = scan;
        int i = code[t].Local;
        if (loop.Modified.Count != 1 || !CountedLoop(f, code, code.IndexOf(loop.Measure), code[b], out int down))
            return null;
        Inference candidate;
        if (down < 0)
        {
            if (t + 3 != b || code[t + 1].Argument < 0 || !TextRead(code[t + 2]) ||
                code[t + 2].Call != "System.String::get_Length()Int32" ||
                args[code[t + 1].Argument].Span is not { } text ||
                loop.Body is not [.., var branch, var literal, { Code: Ret }, var advance, _, _, _] ||
                !branch.Code.IsBranch() || branch.Target != advance.Pc || IntLiteral(literal) == null) return null;
            foreach (var x in loop.Body.TakeWhile(x => x != branch))
                if (x.Code.IsBranch() ? x.Target > branch.Pc :
                    !x.LoadsLocal && x.Argument < 0 && IntLiteral(x) == null && !TextRead(x) &&
                    x.Code is not (Add or Sub or Add_ovf or Sub_ovf)) return null;
            candidate = new(facts => ContinuedPrefix(f, loop, facts, i, text.Length, literal.Pc, advance.Pc),
                ReadOnly: true);
        }
        else
        {
            // A descending first-hit search cannot step past a guaranteed
            // hit. Try the lower bound in the caller's comparison.
            // Both the initial bound and every decrement must prove it.
            if (!loop.Body.Any(x => x.Code == Ret) ||
                loop.Body is not [.., { LoadsLocal: true } load, var one, { Code: Sub or Sub_ovf }, { StoresLocal: true }] ||
                load.Local != i || IntLiteral(one) != 1) return null;
            candidate = DescendingSearch(f, i);
        }
        _hasTextSearch = true;
        return new() { [loop.Cut] = InferReadOnly(loop, candidate) };
    }

    Inference DescendingSearch(Frame f, int i)
    {
        _hasTextSearch = true;
        Val bound = _searchBound is { } hint && hint.Method == f.Method ? hint.Bound : ZeroIndex;
        return new(facts =>
        {
            Val size = facts.Head.Locals[i];
            Val remaining = CounterFacts(facts, size, ZeroIndex, i);
            facts.Add(_s.Compare("bvsge", size, bound));
            return remaining;
        }, ReadOnly: true);
    }
}
