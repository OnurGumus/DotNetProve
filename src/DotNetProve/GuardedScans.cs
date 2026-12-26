using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // F# commonly expresses early return as "while searching && i < n".
    // The guard is evaluated in the IL interpreter, including after the
    // final update. Only a continuing search needs the prefix invariant.
    Dictionary<int, Loop>? GuardedScans(Frame f, Val[] args)
    {
        if (!f.Method.M.IsFSharp || Bound != null || f.LocalRegion.Any(r => r >= 0) ||
            f.ArgRegion.Any(r => r >= 0) || f.LocalSlots.Length == 0 ||
            Instructions(f, true, forwardSwitches: true) is not { } code ||
            code.Any(x => x.SwitchTargets != null)) return null;
        Dictionary<int, Loop>? loops = null;
        foreach (var back in code.Where(x => x.Code is Brtrue or Brtrue_s && x.Target < x.Pc))
        {
            int h = code.FindIndex(x => x.Pc == back.Target);
            if (h < 1 || code[h - 1] is not { Code: Br or Br_s } enter ||
                enter.Target <= back.Target || enter.Target >= back.Pc ||
                code.Any(x => (x.Pc < back.Target || x.Pc >= back.End) &&
                    ControlFlow.EntersLoop(x.Target, back.Target, enter.Target, back.End))) continue;
            int t = code.FindIndex(x => x.Pc == enter.Target);
            if (t < h) continue;
            var guard = code.GetRange(t, code.IndexOf(back) - t);
            // Replaying this test must have no side effects. Only the final
            // branch can jump backward, and all other targets stay in it.
            if (guard.Any(x => x.Code.IsBranch() ? x.Target <= x.Pc || x.Target > back.Pc :
                !x.LoadsLocal && x.Argument < 0 && IntLiteral(x) == null &&
                x.Code is not (Nop or Ldlen or Conv_i4 or Clt or Cgt) &&
                !(x.Call == "System.String::get_Length()Int32" && PureAnnotation(f.Method.M, x)))) continue;
            guard.RemoveAll(x => x.Code == Nop);
            int cmp = guard.FindIndex(x => x.Code is Clt or Cgt);
            if (cmp < 3 || !guard[0].LoadsLocal) continue;
            int at = guard.FindIndex(1, x => x.LoadsLocal);
            if (at < 1 || at + 1 >= cmp) continue;
            int flag = guard[0].Local, i = guard[at].Local;
            if (i == flag || (uint)i >= f.LocalSlots.Length || f.LocalSlots[i] != ScalarSlot("Int32")) continue;
            var test = guard.GetRange(at + 1, cmp - at - 1);
            var loop = new Loop(back.Target, enter, enter.Target, back.End, -1) { GuardSlot = flag };
            loop.Body.AddRange(code.GetRange(h, t - h));
            if (loop.Body.Any(x => x.Code.IsBranch() ? x.Target <= x.Pc || x.Target > loop.Test :
                !x.LoadsLocal && !x.StoresLocal && x.Argument < 0 && IntLiteral(x) == null &&
                x.Code is not (Nop or Ldelem or Ldelem_i4 or Ldlen or Conv_i4 or Add or Sub or Rem or Ceq or Stelem_i4)
                && !(x.Code is ILOpCode.Call or Callvirt &&
                    (x.Call is "System.String::get_Length()Int32" or "System.String::get_Chars(Int32)Char" &&
                        PureAnnotation(f.Method.M, x) ||
                    world.Resolve(f.Method.M, MetadataTokens.EntityHandle(x.Operand)).Def is { } method &&
                        !WritesMemory(method))))) continue;
            foreach (var x in loop.Body.Where(x => x.StoresLocal)) loop.Modified.Add((false, x.Local));
            if (!loop.Modified.Contains((false, flag)) || !loop.Modified.Contains((false, i)) ||
                loop.Modified.Any(x => (uint)x.Slot >= f.LocalSlots.Length ||
                    f.LocalSlots[x.Slot] != ScalarSlot("Int32") && f.LocalSlots[x.Slot].Type != "Boolean" &&
                    f.LocalSlots[x.Slot] != ScalarSlot("Char"))) continue;
            TrimFallthrough(loop.Body, loop.Test);
            var candidate = GuardedCandidate(f, args, loop, i, test, guard[cmp].Code == Cgt);
            if (candidate == null) continue;
            loops ??= PrefixScans(f) ?? new();
            loops[loop.Cut] = InferReadOnly(loop, candidate);
        }
        return loops;
    }

    Inference? GuardedCandidate(Frame f, Val[] args, Loop loop, int i, List<Instruction> test, bool descending)
    {
        if (descending)
        {
            if (test is not [{ Code: Ldc_i4_0 }] || loop.Body is not
                [.., { LoadsLocal: true } load, { Code: Ldc_i4_1 }, { Code: Sub }, { StoresLocal: true } store] ||
                load.Local != i || store.Local != i || !f.ArgSlots.Any(x => x.Kind == 't')) return null;
            return DescendingSearch(f, i);
        }
        if (loop.Body is not [.., { LoadsLocal: true } cursor, { Code: Ldc_i4_1 }, { Code: Add },
            { StoresLocal: true } update] || cursor.Local != i || update.Local != i) return null;
        var body = loop.Body.GetRange(0, loop.Body.Count - 4);
        if (test is [var source, { Code: Ldlen }, { Code: Conv_i4 }] && source.Argument >= 0 &&
            f.ArgSlots[source.Argument].Elem == "Int32" && args[source.Argument].Span != null)
        {
            if (body is [var input, { LoadsLocal: true } index, { Code: Ldelem_i4 }, ..] &&
                input.Argument == source.Argument && index.Local == i) return TailThresholds(loop, input, index);
            return SumScan(f, loop, i, body, test);
        }
        if (HasPrefixScan && test[0].LoadsLocal)
            return FrequencyComparison(loop, i, body, test) ?? FrequencyOwners(loop, i, body, test);
        if (body is not [.., { Code: Beq or Beq_s } branch, var literal, { StoresLocal: true } result] ||
            result.Local != loop.GuardSlot || IntLiteral(literal) == null || branch.Target <= result.Pc ||
            branch.Target > cursor.Pc || body.Any(x => x.Code == Stelem_i4)) return null;
        Val? length = test switch
        {
            [var text, { Call: "System.String::get_Length()Int32" }] when text.Argument >= 0 =>
                args[text.Argument].Span?.Length,
            [var grid, { Code: Ldlen }, { Code: Conv_i4 }] when grid.Argument >= 0 &&
                ReferenceEquals(args[grid.Argument], _integerGrid?.Input) => _integerGrid!.Size,
            _ => null
        };
        if (length == null) return null;
        _hasTextSearch = true;
        return new(facts => ContinuedPrefix(f, loop, facts, i, length, literal.Pc, branch.Target), ReadOnly: true);
    }
}
