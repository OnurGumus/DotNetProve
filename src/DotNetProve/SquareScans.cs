using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    Func<Val, Val, Cond, Cond>? _pairPredicate;
    int _gridSide;

    // An unsuccessful induction is not a counterexample. Run both the
    // specification and the implementation from entry on small symbolic
    // squares. A successful run here can never prove the original spec.
    (Proof Proof, string Result)? ConfirmPairFailure(Func<Proof, string> run)
    {
        for (int side = 1; side <= 2; side++)
        {
            var example = new Proof(world, nativeWidth)
            {
                AliasCase = AliasCase, RecursivePeers = RecursivePeers, _shortInputs = true, _gridSide = side
            };
            try
            {
                string result = run(example);
                if (example.Refuted && example.Found.Count > 0 &&
                    example.Found.All(f => f is { Failure: "returns false" or "reads a grid out of range",
                        Answer: "sat", UnderInvariant: false }))
                    return (example, result);
            }
            catch (Exception e) when (e is Unsupported or PossibleEscape) { }
        }
        return null;
    }

    // The mathematical count before (row,col). Give the empty prefix its
    // value and identify the end of each row with the next row's start.
    Val PairPrefix(Val row, Val col)
    {
        Val zero = Smt.Const(0, 32);
        var end = _s.And(_s.NonZero(col), _s.Compare("=", col, _integerGrid!.Size));
        Val r = _s.Ite(end, _s.Binary("bvadd", row, Smt.Const(1, 32)), row);
        Val c = _s.Ite(end, zero, col);
        var empty = _s.And(_s.Compare("=", r, zero), _s.Compare("=", c, zero));
        return _s.Ite(empty, zero, _s.Name($"(pair_prefix {r.Smt} {c.Smt})", 32));
    }

    Dictionary<int, Loop>? SquareScans(Frame f, Val[] args)
    {
        if (_integerGrid is not { } grid || !args.Any(v => ReferenceEquals(v, grid.Input)) ||
            f.LocalSlots.Length == 0 || f.LocalRegion.Any(r => r >= 0) || f.ArgRegion.Any(r => r >= 0) ||
            Instructions(f, false) is not { } code) return null;
        if (f.Method.M.IsFSharp) TrimFallthrough(code, code[^1].End);
        var branches = code.Where(x => x.Code.IsBranch()).ToArray();

        // Only infer the headers. ProveLoop still executes the original
        // tests, body, calls and returns, and checks the proposed facts.
        Loop? Scan(Instruction enter, Instruction back)
        {
            if (enter.Code is not (Br or Br_s) || back.Target != enter.End || enter.Target >= back.Pc ||
                !CountedLoop(f, code, code.IndexOf(enter), back, out int down) || down >= 0)
                return null;
            var loop = new Loop(enter.End, enter, enter.Target, back.End, -1);
            foreach (var x in code.Where(x => x.Pc >= loop.Header && x.Pc < loop.Test))
            {
                if (x.StoresLocal) loop.Modified.Add((false, x.Local));
                else if (!x.LoadsLocal && x.Argument < 0 && !x.Code.IsBranch() && IntLiteral(x) == null &&
                    x.Code is not (Ldelem_ref or Ldelem_i4 or Ldlen or Conv_i4 or Add or Add_ovf or Sub or Sub_ovf or Cgt_un or Ret or ILOpCode.Call))
                    return null;
                loop.Body.Add(x);
            }
            return WritesOnlyInt32Locals(f, loop) ? loop : null;
        }
        int Cursor(Loop loop) => code.First(x => x.Pc == loop.Test).Local;
        if (branches is [var start, var compare, var finish] && Scan(start, finish) is { } scan &&
            compare.Code is Beq or Beq_s or Bne_un or Bne_un_s && scan.Modified.Count == 1 &&
            scan.Body is [.., var branch, var literal, { Code: Ret }, var advance, _, _, _] &&
            branch == compare && compare.Target == advance.Pc && IntLiteral(literal) != null)
        {
            // A comparison that did not return must have taken the branch.
            // Replay its read-only operands for an arbitrary earlier index.
            var operands = scan.Body.TakeWhile(x => x != compare).ToArray();
            if (operands.Any(x => !x.LoadsLocal && x.Argument < 0 && IntLiteral(x) == null &&
                x.Code is not (Ldelem_ref or Ldelem_i4))) return null;
            int i = Cursor(scan);
            Val Generate(LoopFacts facts) =>
                ContinuedPrefix(f, scan, facts, i, grid.Size, literal.Pc, advance.Pc);
            return new() { [scan.Cut] = InferReadOnly(scan, new(Generate)) };
        }

        // A reference sum adds the indicator of a static predicate.
        // Roslyn lowers "hit ? 1 : 0" to a comparison with zero. Both
        // that addition and the implementation's conditional update must
        // preserve the same count, including across row boundaries.
        bool reference = _pairPredicate == null;
        bool conditional = branches.Length == 5;
        if ((!conditional && (!reference || branches.Length != 4)) ||
            Scan(branches[0], branches[^1]) is not { } outer || Scan(branches[1], branches[^2]) is not { } inner ||
            branches[1].Pc < outer.Header || inner.Exit >= outer.Test ||
            inner.Modified.Count != 2 || outer.Modified.Count != 3) return null;
        if (conditional)
        {
            var skip = branches[2];
            if (skip.Pc < inner.Header || skip.Pc >= inner.Test || skip.Target <= skip.Pc || skip.Target >= inner.Test)
                return null;
        }
        int left = Cursor(outer), right = Cursor(inner);
        if (inner.Modified.Contains((false, left))) return null;
        int total = inner.Modified.Single(x => x.Slot != right).Slot;

        Func<State, bool>? beginCount = null;
        if (reference)
        {
            var terms = inner.Body;
            // F# can emit "if predicate then count <- count + 1".
            // In both forms the predicate receives the two loop indices.
            if (terms is not [.., { Code: Add or Add_ovf }, { StoresLocal: true } update, _, _, _, _] ||
                (conditional ? terms is not [_, _, _, _, { Code: Brfalse or Brfalse_s }, { LoadsLocal: true }, { Code: Ldc_i4_1 }, _, _, _, _, _, _]
                    : terms is not [{ LoadsLocal: true }, _, _, _, _, { Code: Ldc_i4_0 }, { Code: Cgt_un }, _, _, _, _, _, _]))
                return null;
            int argStart = conditional ? 0 : 1;
            if (terms.GetRange(argStart, 4) is not [{ Argument: 0 }, { LoadsLocal: true } a,
                    { LoadsLocal: true } b, { Code: ILOpCode.Call } call] ||
                args is not [var input] || !ReferenceEquals(input, grid.Input) ||
                terms[conditional ? 5 : 0].Local != total || update.Local != total || a.Local != left || b.Local != right ||
                world.Resolve(f.Method.M, MetadataTokens.EntityHandle(call.Operand)).Def is not { } fn ||
                fn.M.R.GetMethodDefinition(fn.H).DecodeSignature(new TypeText(fn.M), null) is not
                    { Header.IsInstance: false, ParameterTypes: ["Int32[][]", "Int32", "Int32"], ReturnType: "Boolean" })
                return null;
            RequireReadOnlyPredicate(fn, "a grid predicate that writes memory");
            beginCount = entry =>
            {
                if (_pairPredicate != null || !ReferenceEquals(entry.Args[0], input)) return false;
                var memory = entry.Mem;
                var checks = f.ChecksAt(call.Pc);
                _pairPredicate = (r, c, path) => PredicateResult(Run(fn, [input, r, c], [], path, memory, checks: checks));
                _s.Defs.Append("(declare-fun pair_prefix ((_ BitVec 32) (_ BitVec 32)) (_ BitVec 32))\n");
                _inferredOrderState.Add("pair_prefix");
                return true;
            };
        }

        Val Count(LoopFacts facts, bool wholeRows)
        {
            var head = facts.Head;
            Val r = head.Locals[left], c = wholeRows ? Smt.Const(0, 32) : head.Locals[right];
            Val remaining = CounterFacts(facts, wholeRows ? r : c, grid.Size, -1);
            Val result = head.Locals[total];
            // Prove the range as an obligation. Never restrict the input
            // to make the largest possible count fit in a signed integer.
            Val limit = Smt.Const(46340, 32);
            facts.Add(_s.Compare("bvule", grid.Size, limit));
            Val capacity = _s.Binary("bvadd", _s.Binary("bvmul", r, limit), c);
            facts.Add(_s.Compare("bvule", result, capacity));
            facts.Add(_s.Compare("=", result, PairPrefix(r, c)));
            if (!wholeRows && facts.Assuming)
            {
                // Instantiate only the definition of the SPECIFICATION at
                // this pair. The actual counter update is still an obligation.
                var inside = _s.And(_s.Compare("bvult", r, grid.Size), _s.Compare("bvult", c, grid.Size));
                var hit = _pairPredicate!(r, c, _s.And(head.Path, inside));
                Val one = Smt.Const(1, 32);
                var next = PairPrefix(r, _s.Binary("bvadd", c, one));
                var sum = _s.Binary("bvadd", PairPrefix(r, c), _s.Ite(hit, one, Smt.Const(0, 32)));
                head.Path = _s.And(head.Path, _s.Or(_s.Not(inside), _s.Compare("=", next, sum)));
            }
            return remaining;
        }
        _nestedLoops = true;
        outer.Children.Add(inner.Cut, InferReadOnly(inner, new(facts => Count(facts, false))));
        return new() { [outer.Cut] = InferReadOnly(outer, new(facts => Count(facts, true), Applicable: beginCount)) };
    }
}
