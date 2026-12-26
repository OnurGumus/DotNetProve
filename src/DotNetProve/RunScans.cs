using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // A character computed before an in-place scan suggests one output
    // position to track. Its value and the proposed bounds must be proved.
    sealed record RunObservation(SpanV Text, string Memory, Val A, Val B, Val Position, Val Expected);
    RunObservation? _runObservation;
    sealed record RunModel(RunObservation Observation, Func<Val, Val> Width);
    RunModel? _runs;

    // A piecewise constant score suggests the cost of finishing one run.
    // The inferred recurrence uses only a total function on bit vectors.
    // The real C# helper still executes and must agree at every update.
    Func<Val, Val>? ThresholdScore(MethodRef fn)
    {
        var md = fn.M.R.GetMethodDefinition(fn.H);
        if (md.RelativeVirtualAddress == 0 || md.DecodeSignature(new TypeText(fn.M), null) is not
            { Header.IsInstance: false, ParameterTypes: ["Int32"], ReturnType: "Int32" }) return null;
        var frame = new Frame { Method = fn, Il = fn.M.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader() };
        if (Instructions(frame, false) is not { } code) return null;
        var cases = new List<(string Comparison, Val Limit, Val Score)>();
        Val Literal(int n) => Smt.Const(unchecked((uint)n), 32);
        int i = 0;
        while (i + 2 < code.Count && code[i].Argument == 0 && IntLiteral(code[i + 1]) is int limit)
        {
            var branch = code[i + 2];
            // F# branches past an immediate return on the complementary test.
            if (branch.Code is Bne_un or Bne_un_s or Bge or Bge_s)
            {
                if (i + 5 >= code.Count || branch.Target != code[i + 5].Pc ||
                    IntLiteral(code[i + 3]) is not int value || code[i + 4].Code != Ret) return null;
                cases.Add((branch.Code is Bne_un or Bne_un_s ? "=" : "bvslt", Literal(limit), Literal(value)));
                i += 5;
                continue;
            }
            if (branch.Code is not (Beq or Beq_s or Blt or Blt_s)) return null;
            int target = code.FindIndex(x => x.Pc == branch.Target);
            if (target <= i || target + 1 >= code.Count || IntLiteral(code[target]) is not int score ||
                code[target + 1].Code != Ret) return null;
            cases.Add((branch.Code is Beq or Beq_s ? "=" : "bvslt", Literal(limit), Literal(score)));
            i += 3;
        }
        if (i + 1 >= code.Count || IntLiteral(code[i]) is not int last || code[i + 1].Code != Ret) return null;
        cases.Reverse();
        return n => cases.Aggregate(Literal(last), (v, c) => _s.Ite(_s.Compare(c.Comparison, n, c.Limit), c.Score, v));
    }

    Dictionary<int, Loop>? RunScan(Frame f, Val[] args)
    {
        if (_runObservation is not { } obs || Bound != null || !args.Any(a => a.Span == obs.Text) ||
            f.LocalRegion.Any(r => r >= 0) || f.ArgRegion.Any(r => r >= 0) ||
            Instructions(f, true, forwardSwitches: true) is not { } code || code.Any(x => x.SwitchTargets != null) ||
            ReadOnlyScan(code, x => x.Code is Ldelem_u2 or Stelem_i2 or Conv_u2 or Rem or ILOpCode.Call) is not { } scan)
            return null;
        var (loop, t, b) = scan;
        if (!CountedLoop(f, code, code.IndexOf(loop.Measure), code[b], out int down) || down >= 0 ||
            !WritesOnlyInt32Locals(f, loop) || code.Skip(b + 1).ToArray() is not [{ LoadsLocal: true } total, { Code: Ret }] ||
            !loop.Modified.Contains((false, total.Local))) return null;
        int cursor = code[t].Local;
        if (loop.Body.Count < 4) return null;
        var body = loop.Body.GetRange(0, loop.Body.Count - 4);
        TrimFallthrough(body, loop.Body[^4].Pc);
        if (body is not [.., { LoadsLocal: true } prev, { Code: Ldc_i4_1 }, { Code: Add or Add_ovf },
            { StoresLocal: true } start] || prev.Local != cursor ||
            start.Local == total.Local || start.Local == cursor || total.Local == cursor) return null;

        int input = Array.FindIndex(args, x => x.Span == obs.Text);
        if (WholeArray(args[input]) == null || Smt.NullOf(args[input]).K != false) return null;
        bool writer = loop.Body.Any(x => x.Code == Stelem_i2);
        var calls = loop.Body.Where(x => x.Code == ILOpCode.Call).ToList();
        if (writer)
        {
            if (_runs?.Observation != obs || calls.Count != 0 || b != t + 4 || code[t + 1].Argument != input ||
                code[t + 2].Code != Ldlen || code[t + 3].Code != Conv_i4) return null;
        }
        else
        {
            if (b != t + 2 || code[t + 1].Argument < 0 || f.ArgSlots[code[t + 1].Argument] != ScalarSlot("Int32") ||
                calls is not [var call] || world.Resolve(f.Method.M, MetadataTokens.EntityHandle(call.Operand)).Def is not { } fn ||
                ThresholdScore(fn) is not { } width || _runs != null && _runs.Observation != obs) return null;
            if (_runs == null)
            {
                _runs = new(obs, width);
                RequireExactWitness("run lengths");
                foreach (string name in new[] { "run_start", "run_total" })
                {
                    _s.Defs.Append($"(declare-fun {name} ((_ BitVec 32)) (_ BitVec 32))\n");
                    _inferredOrderState.Add(name);
                }
            }
        }

        _hasRollingPrefix = true;
        var model = _runs!;
        bool Applicable(State st) => st.Args[input].Span == obs.Text && MemoryVersion(st.Mem, obs.Text.Mem) == obs.Memory;
        Val Generate(LoopFacts facts) => RunFacts(facts, model, facts.Head.Locals[cursor],
            facts.Head.Locals[start.Local], facts.Head.Locals[total.Local], writer ? null : args[code[t + 1].Argument]);
        return new() { [loop.Cut] = InferReadOnly(loop, new(Generate, writer ? input : null, Applicable, ReadOnly: !writer)) };
    }

    Val RunFacts(LoopFacts facts, RunModel model, Val i, Val start, Val used, Val? limit)
    {
        var obs = model.Observation;
        var text = obs.Text;
        Val n = text.Length, a = obs.A, b = obs.B;
        Val Add(Val x, Val y) => _s.Binary("bvadd", x, y);
        Val Subtract(Val x, Val y) => _s.Binary("bvsub", x, y);
        Cond Eq(Val x, Val y) => _s.Compare("=", x, y);
        Cond Le(Val x, Val y) => _s.Compare("bvule", x, y);
        Cond Lt(Val x, Val y) => _s.Compare("bvult", x, y);
        Val At(string fn, Val k) => _s.Ite(Eq(k, ZeroIndex), ZeroIndex, _s.Name($"({fn} {k.Smt})", 32));
        Val Total(Val k) => At("run_total", k);
        Val Start(Val k) => At("run_start", k);
        Val Original(Val k) => facts.At(facts.Entry, text, k);
        Val Current(Val k) => facts.At(facts.Head, text, k);

        Val remaining = CounterFacts(facts, i, limit ?? n, -1);
        if (limit != null) facts.Add(Le(limit, n));
        facts.Add(Le(used, start));
        facts.Add(Le(start, i));
        facts.Add(Eq(start, Start(i)));
        facts.Add(Eq(used, Total(i)));
        facts.Add(Eq(used, Total(start)));

        // These functions are defined by induction on the input length.
        // An unfinished run contributes nothing until its last character.
        if (facts.Assuming)
        {
            Val next = Add(i, OneIndex);
            Cond more = _s.And(Lt(next, n), Eq(Original(i), Original(next)));
            Val cost = model.Width(Subtract(next, start));
            facts.Add(_s.Or(Eq(i, n), Eq(Start(next), _s.Ite(more, start, next))));
            facts.Add(_s.Or(Eq(i, n), Eq(Total(next), _s.Ite(more, used, Add(used, cost)))));
        }
        if (limit != null) return remaining;

        facts.Add(facts.All(i, n, k => Eq(Current(k), Original(k))));
        facts.Add(_s.Or(Lt(i, a), _s.Or(Le(b, i), Eq(start, a))));
        Cond pending = Lt(i, b);
        Val offset = Total(a), end = Total(b);
        facts.Add(_s.Or(pending, Le(offset, end)));
        facts.Add(_s.Or(pending, Le(end, used)));
        facts.Add(_s.Or(pending, Eq(end, Add(offset, model.Width(Subtract(b, a))))));
        facts.Add(_s.Or(pending, Eq(Current(Add(offset, obs.Position)), _s.Resize(obs.Expected, 16, false))));
        return remaining;
    }
}
