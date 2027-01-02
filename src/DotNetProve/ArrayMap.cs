using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // for (int i = 0; i < source.Length; i++) destination[i] = expression;
    // The induction hypothesis uses the same expression at every completed
    // index. ProveLoop still runs the store and checks the whole prefix.
    Loop? ArrayMap(Frame f, Val[] args, List<Instruction> code, int b)
    {
        if (b < 4) return null;
        int h = code.FindIndex(x => x.Pc == code[b].Target);
        if (h < 3 || code[h - 1].Code is not (Br or Br_s)) return null;
        int t = code.FindIndex(x => x.Pc == code[h - 1].Target);
        if (t - h < 8 || b - t is not (4 or 5) || code[b - 2].Code != Ldlen || code[b - 1].Code != Conv_i4 ||
            ReadLoopLoad(f, code, t + 1) is not var (source, bound) || t + 3 + source.Size != b) return null;
        // A bound, destination or operand may take two instructions
        // (load closure, load field). Keep the original IL for execution.
        int first = bound.Elem == "Int32" && IntLiteral(code[h - 3]) == 1 ? 1 : 0;
        if (!CountedLoop(f, code, h - 1, code[b], out int countdown, first) || countdown >= 0) return null;
        int i = code[t].Local;
        if (source.Local && source.Field == null && bound is { Type: "array", Elem: "Char" })
            return CharacterMap(f, code, h, t, b, i, source.Index);
        if (bound is not { Type: "array", Elem: "Int32" } ||
            ReadLoopLoad(f, code, h) is not var (dest, target)) return null;
        bool outputBound = (source.Local || source.Field != null) && source == dest;
        if (first == 1 && !outputBound) return null;
        int start = h + dest.Size + 1, store = t - 5;
        if (start >= store || !code[start - 1].LoadsLocal || code[start - 1].Local != i) return null;
        if (target.Type != "array" || (target.Elem, code[store].Code) is not
            (("Boolean", Stelem_i1) or ("Int32", Stelem_i4))) return null;
        if (code.Any(x => x.Code.IsBranch() && x != code[b] &&
            ControlFlow.EntersLoop(x.Target, code[h].Pc, code[t].Pc, code[b].End))) return null;

        // A fresh destination can be shorter than its source. Replay the
        // actual index arithmetic for each earlier assignment, including
        // reflected indices and reads from an already computed prefix.
        // A final search or contracted scalar call suggests a relation
        // on the cell. Plain scalar helpers can run inside the expression.
        MappedSearch? search = !outputBound && !source.Local && source.Field == null && dest.Local && target.Elem == "Int32" &&
            code[store - 1].Code == Call ? SearchResult(f, code[store - 1]) : null;
        // Small concrete maps are cheaper and give exact witnesses by
        // executing the stores, including searches on aliased inputs.
        if (search != null && args[source.Index].Span?.Length.K is <= 3) return null;
        int end = search == null ? store : store - 1;
        bool hasHelper = false;
        Callee? summary = null;
        for (int j = start; j < end; j++)
        {
            var x = code[j];
            if (x.Code == Call && MapScalar(f.Method.M, x, out var contract))
            {
                hasHelper = true;
                if (contract == null) continue;
                if (j != store - 1 || target.Elem != "Int32") return null;
                summary = contract;
                end = j;
                break;
            }
            if (ReadLoopLoad(f, code, j) is var (load, type))
            {
                int after = j + load.Size;
                if (after > end) return null;
                if (!outputBound && load == source && after + 1 < end && code[after].LoadsLocal &&
                    code[after].Local == i && code[after + 1].Code == Ldelem_i4)
                {
                    j = after + 1;
                    continue;
                }
                if (type == ScalarSlot("Int32") ||
                    outputBound && type is { Type: "array", Elem: "Int32" } && (load != dest || first == 1) ||
                    search != null && !load.Local && (type is { Type: "array", Elem: "Int32" } || type == ScalarSlot("Int64")))
                {
                    j = after - 1;
                    continue;
                }
            }
            if (outputBound && x.Code is Ldelem_i4 or Ldlen or Conv_i4 or Shr ||
                IntLiteral(x) != null || x.Code is Add or Sub or And or Or or Xor or Clt or Cgt or Ceq) continue;
            return null;
        }

        // Without array reads, each cell depends only on its own index. Then
        // it doesn't matter which other references share the output.
        bool readsArray = code.Skip(start).Take(store - start).Any(x => x.Code == Ldelem_i4) || search != null;
        bool Ready(State st) =>
            ProofRules.LoopContext(st.Stack.Count, _quiet, _constructing, _indices.Count, !_cctorOf.IsNil) &&
            st.Locals[i].K == (ulong)first && WholeArray(dest.Read(st)) is int dst &&
            (outputBound || search != null ?
                (outputBound || WholeArray(source.Read(st)) != null) &&
                (outputBound && !readsArray || !_regions[dst].PreExisting && !st.Args.Any(a => a.Span?.Mem == dst)) :
                WholeArray(source.Read(st)) is int src &&
                (src != dst || !code.Skip(start).Take(store - start).Any(x => x.Code == Ldelem_i4)));

        Val? previous = null;
        Val Generate(LoopFacts facts)
        {
            State head = facts.Head;
            var output = dest.Read(head).Span!;
            Val index = head.Locals[i];
            Val length = outputBound ? output.Length : source.Read(head).Span!.Length;
            if (!outputBound) facts.Add(_s.Compare("=", length, output.Length));
            Val remaining = CounterFacts(facts, index, length, countdown);
            if (first == 1)
            {
                facts.Add(_s.Compare("bvsge", index, OneIndex));
                Val zero = Smt.Const(0, 32);
                facts.Add(_s.Compare("=", facts.At(head, output, zero), facts.At(facts.Entry, output, zero)));
                // Establish the range before replaying arithmetic that reads
                // an earlier result. The induction step checks both facts.
                facts.Add(facts.All(OneIndex, index, k => _s.Compare("bvule", facts.At(head, output, k), k)));
            }
            Cond Matches(Val k, Cond range)
            {
                var path = head.Fork(code[start].Pc, range);
                path.Locals[i] = k;
                for (int j = start; j < end; j++)
                {
                    State? next = null;
                    Step(f.Method.M, f, path, s =>
                    {
                        if (next != null) throw new Unsupported("a branching array map expression");
                        next = s;
                    }, []);
                    if (next == null || next.Pc != code[j].End)
                        throw new Unsupported("a non-linear array map expression");
                    path = next;
                }
                Val cell = facts.At(head, output, k);
                if (search != null) return MappedBoundary(facts, search, path, cell);
                if (summary != null) return MappedPostcondition(f, code[end], summary, path, cell);
                if (path.Stack is not [{ Width: 32 } value]) throw new Unsupported("an invalid array map expression");
                return _s.Compare("=", cell, _s.Resize(value, output.ElemBytes * 8, false));
            }

            // A rank argument identifies an original item. Track the
            // other observer in the result array, in either argument order.
            var probes = SpecOnlyIndices(args);
            if (probes.Length > 1 && _sortedSnapshots.Count != 0)
                probes = probes.Where(p => !_sortedSnapshots.Values.Any(s =>
                    s.Items.Any(item => item.Index.Smt == p.Smt))).ToArray();
            if (search != null && probes is [var observed])
            {
                Cond done = _s.Compare("bvult", observed, index);
                Val cell = facts.At(head, output, observed);
                if (facts.Assuming) previous = cell;
                Cond claim = _s.Or(_s.Not(done), Matches(observed, _s.And(head.Path, done)));
                if (facts.BeforeStep is { } before && previous != null)
                {
                    // Split preservation on whether the store just wrote
                    // this cell. Both implications are proof obligations.
                    Cond written = _s.Compare("=", observed, before[i]);
                    facts.Add(_s.Or(written, _s.Compare("=", cell, previous)));
                    facts.Add(_s.Or(_s.Not(written), claim));
                    facts.Add(_s.Or(written, claim));
                }
                else facts.Add(claim);
            }
            else facts.Add(Quantify(Smt.Const((uint)first, 32), index, head, f, false, false, Matches));
            return remaining;
        }

        var loop = new Loop(code[h].Pc, code[h - 1], code[t].Pc, code[b].End, -1);
        bool track = source.Field != null || dest.Field != null || hasHelper || outputBound || search != null;
        bool Applicable(State st)
        {
            // Discovery can still reject another loop in this method.
            // Register replay sites only once this map actually runs.
            if (!Ready(st)) return false;
            if (summary != null) (_mapContractSites ??= []).Add((f.Method, code[end].Pc));
            if (track) _retryScanPrefix = true;
            return true;
        }
        var candidate = new Inference(Generate, Applicable: Applicable) { Output = dest };
        loop.Body.AddRange(code.GetRange(h, t - h));
        loop.Modified.Add((false, i));
        return track ? TrackScan(loop, candidate) : loop with { Inferred = candidate };
    }

    // Replaying an expression at an arbitrary earlier index must not
    // allocate, observe mutable state or change memory. Validate the IL
    // even for scalar signatures. Neither a static method nor an integer
    // return type by itself guarantees a pure computation.
    bool MapScalar(Module m, Instruction site, out Callee? contract)
    {
        contract = null;
        var call = world.Resolve(m, MetadataTokens.EntityHandle(site.Operand));
        if (call.HasThis || call.Def is not { } helper || helper.M != m ||
            call.Sig.ReturnType is not ("Int32" or "Boolean") ||
            call.Sig.ParameterTypes.Any(t => t != "Int32") || !FoldMethod(call) ||
            TrustedContract(helper) || OpaqueHelper(helper) || WritesMemory(helper)) return false;
        var block = Contracts(helper);
        var body = m.Pe.GetMethodBody(m.R.GetMethodDefinition(helper.H).RelativeVirtualAddress);
        if (!body.ExceptionRegions.IsEmpty || block.GuardEnd != 0 ||
            Instructions(new Frame { Method = helper, Il = body.GetILReader() }, false) is not { } ops) return false;
        bool ensures = false;
        foreach (var op in ops)
        {
            if (op.Argument >= 0 || op.LoadsLocal || op.StoresLocal || IntLiteral(op) != null ||
                op.Code.IsBranch() && op.Target > op.Pc ||
                op.Code is Nop or Ret or Dup or Pop or Add or Sub or Mul or Add_ovf or Sub_ovf or Mul_ovf or
                    And or Or or Xor or Neg or Not or Clt or Cgt or Ceq or Clt_un or Cgt_un) continue;
            if (op.Code != Call || !block.Has || op.Pc >= block.BlockEnd) return false;
            var marker = world.Resolve(m, MetadataTokens.EntityHandle(op.Operand));
            if (!OwnershipIntrinsic(marker) || marker.Key is not (ContractType + "Requires(Boolean)Void" or
                ContractType + "Ensures(Boolean)Void" or ContractType + "Result()!!0`1" or
                ContractType + "EndContractBlock()Void")) return false;
            ensures |= marker.Key == ContractType + "Ensures(Boolean)Void";
        }
        if (!block.Has) return true;
        if (!ensures || call.Sig.ReturnType != "Int32") return false;
        contract = call;
        return true;
    }

    HashSet<(MethodRef Method, int Pc)>? _mapContractSites;

    bool ReplayMapCall(MethodRef method, int pc) =>
        _loopPrefixSites != null && !_mutationTrial && _mapContractSites?.Contains((method, pc)) == true;

    // A fresh summary result inside ForAll cannot represent a different
    // value per index. Evaluate Ensures with Result bound to output[k].
    // This is only a candidate. The normal call in ProveLoop still checks
    // Requires and dependencies and must establish it for the new cell.
    Cond MappedPostcondition(Frame caller, Instruction site, Callee call, State path, Val cell)
    {
        if (path.Stack.Count != call.Sig.ParameterTypes.Length || path.Stack.Any(v => v.Width != 32))
            throw new Unsupported("expected integer arguments for the array map helper");
        string where = Where(caller.Method, site.Pc);
        var pass = new Pass { After = true, Result = cell, Where = where, CallSite = where,
            CallSiteMethod = caller.Method, CallSitePc = site.Pc };
        var exits = Run(call.Def!, path.Stack.ToArray(), [], path.Path, path.Mem, pass);
        return exits.Aggregate(Cond.False, (holds, exit) => _s.Or(holds, exit.Path));
    }

    bool _hasCharacterMap;

    // A conditional character assignment can compile to one store per
    // branch. Replay just the expression at a symbolic earlier index,
    // stopping before each store. The normal loop check executes the stores.
    Loop? CharacterMap(Frame f, List<Instruction> code, int h, int t, int b, int i, int dst)
    {
        if (code.Any(x => x.Code.IsBranch() && x != code[b] &&
            (x.Target <= x.Pc || (x.Pc < code[h].Pc || x.Pc >= code[b].End) &&
                ControlFlow.EntersLoop(x.Target, code[h].Pc, code[t].Pc, code[b].End)))) return null;
        var expression = code.GetRange(h, t - h - 4);
        var stores = expression.Where(x => x.Code == Stelem_i2).Select(x => x.Pc).ToHashSet();
        if (stores.Count == 0) return null;
        foreach (var x in expression)
        {
            if (x.Code.IsBranch() && x.Target <= code[t - 4].Pc ||
                x.LoadsLocal && (x.Local == dst || f.LocalSlots[x.Local] == ScalarSlot("Int32")) ||
                x.Argument >= 0 && (f.ArgSlots[x.Argument].Kind == 't' || f.ArgSlots[x.Argument] == ScalarSlot("Int32")) ||
                IntLiteral(x) != null || x.Code is Add or Sub or Mul or Div or Rem or And or Or or Xor or Shr or
                    Clt or Cgt or Ceq or Stelem_i2 or Nop) continue;
            if (x.Code is ILOpCode.Call or Callvirt)
            {
                var callee = world.Resolve(f.Method.M, MetadataTokens.EntityHandle(x.Operand));
                if (callee.Key is "System.String::get_Length()Int32" or "System.String::get_Chars(Int32)Char")
                {
                    RequireFrameworkMember(callee);
                    continue;
                }
            }
            return null;
        }

        Val Generate(LoopFacts facts)
        {
            State head = facts.Head;
            var output = head.Locals[dst].Span!;
            Val index = head.Locals[i];
            Val remaining = CounterFacts(facts, index, output.Length, -1);
            facts.Add(Quantify(ZeroIndex, index, head, f, false, false, (k, range) =>
            {
                var first = head.Fork(code[h].Pc, range);
                first.Locals[i] = k;
                var work = new Stack<State>();
                work.Push(first);
                Cond matches = Cond.True;
                int steps = 0;
                while (work.TryPop(out var path))
                {
                    if (++steps > 256 || path.Pc >= code[t - 4].Pc)
                        throw new Unsupported("a character assignment needs one store on each path");
                    if (stores.Contains(path.Pc))
                    {
                        if (path.Stack is not [var array, var at, { Width: 32 } value] ||
                            WholeArray(array) != output.Mem || at.Smt != k.Smt)
                            throw new Unsupported("a character assignment must write the current position");
                        Cond same = _s.Compare("=", facts.At(head, output, k), _s.Resize(value, 16, false));
                        matches = _s.And(matches, _s.Or(_s.Not(path.Path), same));
                    }
                    else Step(f.Method.M, f, path, work.Push, []);
                }
                return matches;
            }));
            return remaining;
        }

        bool Applicable(State st) => st.Locals[i].K == 0 && WholeArray(st.Locals[dst]) != null;
        _hasCharacterMap = true;
        var loop = new Loop(code[h].Pc, code[h - 1], code[t].Pc, code[b].End, -1);
        loop.Body.AddRange(code.GetRange(h, t - h));
        loop.Modified.Add((false, i));
        return InferReadOnly(loop, new(Generate, dst, Applicable, LocalDestination: true));
    }
}
