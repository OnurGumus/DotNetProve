using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // An inferred header uses the entry jump as the end of the (empty)
    // annotation block. Generate returns the candidate decreasing measure.
    // ProveLoop runs the original body and checks both induction steps.
    sealed record Inference(Func<LoopFacts, Val> Generate, int? Destination = null, Func<State, bool>? Applicable = null,
        LoopLoad[]? CollectionDestinations = null, bool LocalDestination = false, bool ReadOnly = false,
        Action<State>? OnExit = null, Action<LoopFacts>? Replay = null, bool CheckRangeExit = false)
    {
        public LoopLoad? Output { get; init; } = Destination is int index ? new(index, LocalDestination) : null;
    }

    // A lambda may move an argument or local into a compiler-generated
    // closure. The interpreter permits a single assignment to each field.
    // Resolve the value from the actual state, including its array identity.
    readonly record struct LoopLoad(int Index, bool Local, string? Field = null)
    {
        public int Size => Field == null ? 1 : 2;

        public Val Read(State state)
        {
            var value = (Local ? state.Locals : state.Args)[Index];
            if (Field == null) return value;
            return value.Clo?.Fields.GetValueOrDefault(Field)
                ?? throw new Unsupported("a captured variable read before it is set");
        }
    }

    (LoopLoad Load, Slot Type)? ReadLoopLoad(Frame f, List<Instruction> code, int at)
    {
        var x = code[at];
        int index = x.LoadsLocal ? x.Local : x.Argument;
        var slots = x.LoadsLocal ? f.LocalSlots : f.ArgSlots;
        if ((uint)index >= slots.Length) return null;
        var slot = slots[index];
        if (at + 1 >= code.Count || code[at + 1].Code != Ldfld)
            return (new(index, x.LoadsLocal), slot);
        if (slot is not { Kind: 'c', Type: { } type } || !ClosureModelled(type)) return null;
        int token = code[at + 1].Operand;
        string field = FieldName(f.Method.M, token);
        if (FieldOwner(field) != type || FieldTypeOf(f.Method.M, token) is not { } name ||
            TrySlotOf(name) is not { } fieldType) return null;
        return (new(index, x.LoadsLocal, field), fieldType);
    }

    // Optimized counted loops. The shape selects
    // candidates only. A write to the bound or counter still has to
    // preserve the range and strictly decrease the remaining distance.
    bool CountedLoop(Frame f, List<Instruction> code, int jump, Instruction back, out int countdown, int? initialIndex = 0)
    {
        countdown = -1;
        int t = code.FindIndex(x => x.Pc == code[jump].Target);
        if (t <= jump || !code[t].LoadsLocal) return false;
        int i = code[t].Local;
        if (!BlockRules.LocalSlot(i, f.LocalSlots.Length) || f.LocalSlots[i] != ScalarSlot("Int32")) return false;
        // For i > 0 the guard already guarantees a positive measure on
        // each iteration. The body may take different strides on each path.
        if (back.Code is Bgt or Bgt_s && t + 2 < code.Count && code[t + 2].Pc == back.Pc &&
            IntLiteral(code[t + 1]) == 0)
        {
            countdown = i;
            return true;
        }
        // F# often initializes several local counters together. Each
        // still has to establish its own inferred bounds on entry.
        int init = jump - 1;
        if (f.Method.M.IsFSharp)
            while (init >= 1 && code[init].StoresLocal && code[init].Local != i &&
                IntLiteral(code[init - 1]) != null) init -= 2;
        if (init < 1 || t < jump + 5 || back.Code is not (Blt or Blt_s) ||
            initialIndex != null && IntLiteral(code[init - 1]) != initialIndex ||
            !code[init].StoresLocal || code[init].Local != i ||
            !code[t - 4].LoadsLocal || code[t - 4].Local != i || IntLiteral(code[t - 3]) != 1 ||
            code[t - 2].Code is not (Add or Add_ovf) || !code[t - 1].StoresLocal || code[t - 1].Local != i)
            return false;
        // A bound may be captured by a predicate in the written invariant.
        // Do not evaluate arbitrary calls or branch through a compound guard.
        return code.Skip(t + 1).TakeWhile(x => x.Pc < back.Pc).All(x =>
            x.LoadsLocal || x.Argument >= 0 || IntLiteral(x) != null ||
            x.Code is Ldfld or Ldlen or Conv_i4 || x.Call == "System.String::get_Length()Int32");
    }

    Val CounterFacts(LoopFacts facts, Val index, Val bound, int countdown)
    {
        if (countdown >= 0)
        {
            // A final step may pass zero. Only the entry upper bound is
            // common to all strides. Check it on the same edges as progress.
            facts.Add(_s.Compare("bvsle", index, facts.Entry.Locals[countdown]));
            return _s.Resize(index, 64, true);
        }
        Val zero = Smt.Const(0, 32);
        // With a negative bound the initial test fails at index zero.
        Val limit = _s.Ite(_s.Compare("bvslt", bound, zero), zero, bound);
        facts.Add(_s.And(_s.Compare("bvsge", index, zero), _s.Compare("bvsle", index, limit)));
        return _s.Binary("bvsub", _s.Resize(limit, 64, true), _s.Resize(index, 64, true));
    }

    Dictionary<int, Loop>? InferLoops(Frame f, Val[] args)
    {
        if (!ProofRules.LoopContext(0, _quiet, _constructing, _indices.Count, !_cctorOf.IsNil)) return null;
        if (f.Root && f.ArgSlots.Any(x => x.Kind == 't') && f.ArgSlots.Contains(ScalarSlot("Int32")))
            _searchBound = SearchBound(f, args);
        return OrdinalScans(f, args) ?? GuardedScans(f, args) ?? PairReduction(f, args) ?? PairExtremumScan(f, args)
            ?? WordScan(f, args) ?? RunScan(f, args) ?? FilteredReversal(f, args)
            ?? ReachablePrefixes(f, args) ?? PrefixScans(f) ?? TextSearch(f, args)
            ?? SquareScans(f, args) ?? RollingPrefix(f, args)
            ?? MatchingScan(f, args) ?? IndexScans(f) ?? MergeLoops(f, args) ?? DedupLoops(f, args)
            ?? ArrayScans(f, args) ?? IndependentLoops(f, args)
            ?? RollingRows(f, args) ?? MonotoneSums(f, args) ?? SearchIntervals(f, args)
            ?? SuffixSearches(f, args) ?? PrefixRows(f, args) ?? LivePrefix(f, args) ?? ReferenceScan(f, args) ?? SentinelScan(f);
    }

    // Discover independent loops by back edge. A candidate describes one
    // loop and its write frame. Only execution can tell which collection
    // version or array reaches the cut, including across helper calls.
    Dictionary<int, Loop>? IndependentLoops(Frame f, Val[] args)
    {
        if (Bound != null || f.LocalSlots.Length == 0 || Instructions(f, false) is not { } code) return null;
        var edges = new List<int>();
        for (int b = 0; b < code.Count; b++)
        {
            var back = code[b];
            if (back.Target < 0 || back.Target > back.Pc) continue;
            if (back.Target == back.Pc) return null;
            edges.Add(b);
        }
        if (edges.Count == 0) return null;

        bool maps = CanScan(f, args, allowText: true, allowLocalArray: true);
        var loops = new Dictionary<int, Loop>();
        var counters = new List<int>();
        for (int j = 0; j < edges.Count; j++)
        {
            int b = edges[j];
            // Keep overlapping edges together for bottom-up counter
            // inference. Disjoint scans still get their own write frames.
            if (j > 0 && code[b].Target <= code[edges[j - 1]].Pc ||
                code.Any(x => x.Pc > code[b].Pc && x.Target >= 0 && x.Target <= code[b].Pc))
            {
                counters.Add(b);
                continue;
            }
            var loop = RepeatedCopy(f, code, b) ?? QueueFill(f, code, b) ?? QueueDrain(f, code, b) ?? QueuePartition(f, code, b) ??
                QueueReduction(f, code, b) ?? PrioritySelection(f, code, b) ??
                (maps ? ArrayMap(f, args, code, b) : null) ?? SeriesLoop(f, code, b);
            if (loop == null) counters.Add(b);
            else loops.Add(loop.Cut, loop);
        }
        if (counters.Count != 0)
        {
            if (CounterLoops(f, code, counters) is not { } scalar) return null;
            foreach (var (cut, loop) in scalar) loops.Add(cut, loop);
        }
        return loops;
    }

    // Instantiate a prefix count's defining step only at the arbitrary
    // header. The caller checks cursor bounds first. The implementation
    // must establish the base case and preserve the count in the real IL.
    Val PrefixStep(LoopFacts facts, State snapshot, SpanV src, Val index,
        Func<Val, Val> countAt, Func<Val, Val, Cond> accepts)
    {
        Val count = countAt(index);
        if (facts.Assuming)
        {
            Val item = facts.At(snapshot, src, index);
            Val next = countAt(_s.Binary("bvadd", index, OneIndex));
            Val expected = _s.Binary("bvadd", count, _s.FromCond(accepts(count, item)));
            facts.Add(_s.Or(_s.Compare("=", index, src.Length), _s.Compare("=", next, expected)));
        }
        return count;
    }

    // Only propose facts for zero-based scans with a single entry, a
    // read-only test and no jumps into the loop. Execute the original IL.
    Dictionary<int, Loop>? PrefixScans(Frame f)
    {
        // Building a count or sum table can introduce the first prefix.
        if (!HasPrefixScan && _prefixTables.Count == 0 && !f.LocalSlots.Any(x => x.Elem == "Int32")) return null;
        if (Bound != null || f.LocalRegion.Any(r => r >= 0) || f.ArgRegion.Any(r => r >= 0) ||
            Instructions(f, true, forwardSwitches: true) is not { } code || code.Any(x => x.SwitchTargets != null)) return null;
        Dictionary<int, Loop>? loops = null;
        foreach (var back in code.Where(x => x.Code is Blt or Blt_s && x.Target < x.Pc))
        {
            int h = code.FindIndex(x => x.Pc == back.Target);
            if (h < 3 || code[h - 1] is not { Code: Br or Br_s } enter ||
                !CountedLoop(f, code, h - 1, back, out int down) || down >= 0 ||
                code.Any(x => (x.Pc < back.Target || x.Pc >= back.End) &&
                    ControlFlow.EntersLoop(x.Target, back.Target, enter.Target, back.End))) continue;
            int t = code.FindIndex(x => x.Pc == enter.Target);
            int i = code[t].Local;
            if (t >= code.IndexOf(back)) continue;
            var body = code.GetRange(h, t - h - 4);
            if (f.Method.M.IsFSharp) TrimFallthrough(body, code[t - 4].Pc);
            var test = code.GetRange(t + 1, code.IndexOf(back) - t - 1);
            var loop = new Loop(back.Target, enter, enter.Target, back.End, -1);
            loop.Body.AddRange(code.GetRange(h, t - h));
            loop.Modified.Add((false, i));
            var candidate = CountTable(f, i, body, test) ?? SumTable(f, i, body, test)
                ?? SumScan(f, loop, i, body, test);
            if (!HasPrefixScan && candidate == null) continue;
            candidate ??= OrderedMatchScan(f, loop, i, body, test)
                ?? VariableWindow(f, loop, i, body, test)
                ?? HistogramScan(f, loop, i, body, test) ?? PresenceScan(f, i, body, test)
                ?? FlagFilter(f, loop, i, body, test) ?? CountScan(loop, i, body, test)
                ?? FrequencyComparison(loop, i, body, test) ?? FrequencyOwners(loop, i, body, test)
                ?? RollingScore(f, loop, i, body, test) ?? StableCompaction(loop, i, body, test);
            if (candidate != null && WritesOnlyInt32Locals(f, loop))
                (loops ??= new())[loop.Cut] = InferReadOnly(loop, candidate);
        }
        return loops;
    }

    HashSet<(MethodRef Method, int Pc, string? What)>? _inferredFailureSites;

    bool _rollingTrial, _retryScanPrefix, _twoStepTrial, _singletonTrial;

    // On a counterexample retry each bounded predicate can be evaluated
    // in full. Extra bounds restrict only this fresh proof. Each predicate
    // already has its neutral value beyond the exclusive end.
    Cond? ShortRangePredicate(Val hi, string q, bool exists)
    {
        if (hi.K == 0) return exists ? Cond.False : Cond.True;
        if (hi.K > 32) return null;
        int end = hi.K is ulong fixedEnd ? (int)fixedEnd : ShortArrayLimit;
        if (hi.K == null) _s.Defs.Append($"(assert (bvule {hi.Smt} (_ bv{end} 32)))\n");
        var terms = Enumerable.Range(0, end).Select(j => $"(each_{q} (_ bv{j} 32))");
        return _s.Name($"({(exists ? "or" : "and")} {string.Join(" ", terms)})");
    }

    bool HasPrefixScan => _frequencies.Count != 0 || _windowScan != null || _prefixMatches != null;

    bool HasThreeStepScan => _hasRollingPrefix || _tailIndices != 0;

    bool HasAggregateSpec => _characterCounts.Count != 0 || HasPrefixScan || _words != null || _pairExtremum != null || HasThreeStepScan;

    bool HasTextScan => _repeatedCopy || _hasFilteredReversal || _hasCharacterMap || _words != null || _hasTextSearch;

    public (Proof Proof, string Result)? RetryInferredResult(Func<Proof, string> run)
    {
        if ((_rollingRows || _prefixStep != null) && !Refuted && _loopPrefixSites == null)
            return ConfirmInferredFailure(run);
        if ((!HasTextScan && !HasAggregateSpec) || Refuted || _loopPrefixSites != null || Found.Count == 0) return null;
        if (HasThreeStepScan || _hasVariableWindow || _hasFilteredReversal) return ConfirmInferredFailure(run);
        // A failed pair or prefix update may leave only an inconclusive induction
        // step. Check the actual return even if the abstract exit proved.
        if ((_pairExtremum != null || _prefixMatches != null) && Found.Any(f =>
            f.Failure?.StartsWith("inferred loop invariant", StringComparison.Ordinal) == true))
            return ConfirmInferredFailure(run);
        // A timeout on the final equivalence need not hide a failed
        // bounds check. Try known failing sites first.
        _inferredFailureSites ??= Found.Where(f => f.Failure == "returns false")
            .Select(f => (f.At, f.Pc, (string?)f.Failure)).ToHashSet();
        return _inferredFailureSites.Count == 0 ? null : ConfirmInferredFailure(run);
    }

    // A model at an arbitrary header can contain unreachable values.
    // Retry the same sites from entry, using the short loop prefix also used
    // for mutation checks. Only a failure can replace the original result.
    public (Proof Proof, string Result)? ConfirmInferredFailure(Func<Proof, string> run)
    {
        if (_pairPredicate != null && _canUnrollArrays && ShortInputRun != null && Found.Count == 0)
            return ConfirmPairFailure(run);
        if (_nestedLoops || _machine != null || Found.Count != 0 && !HasTextScan && !HasAggregateSpec && !_rollingRows && _prefixStep == null) return null;
        // A bad rolling update may fail only the proposed invariant.
        // Replay observable checks, including overflow. An overly small
        // candidate bound can fail before the first overflowing addition.
        if ((_prefixStep != null || HasThreeStepScan || _retryScanPrefix || _hasVariableWindow || _hasFilteredReversal) && _loopPrefixSites == null)
        {
            _inferredFailureSites ??= [];
            foreach (var o in _obligations)
                if (o.What == "returns false" || o.What.StartsWith("fails a Contract.Assert", StringComparison.Ordinal) ||
                    o.What.StartsWith("overflows (", StringComparison.Ordinal))
                    _inferredFailureSites.Add((o.AtMethod, o.AtPc, o.What));
        }
        if (_inferredFailureSites == null && (HasAggregateSpec || _hasTextSearch || _repeatedCopy) && _loopPrefixSites == null)
        {
            // A broken count update can invalidate induction even if its
            // proposed exit would satisfy the spec. Check the return itself.
            _inferredFailureSites = _obligations.Where(o => o.What == "returns false")
                .Select(o => (o.AtMethod, o.AtPc, (string?)o.What)).ToHashSet();
        }
        if (_inferredFailureSites == null || _inferredFailureSites.Count == 0) return null;
        // Multiple schedules and score comparisons multiply the number
        // of possible paths. A single item already exercises a score
        // formula. Try two items for an eviction, then the longer search.
        if ((_orderedSchedules > 1 || _priorityUpdates.Count != 0 || _removals.Count != 0) && TryPrefix(true) is { } small) return small;
        return TryPrefix(false);

        (Proof Proof, string Result)? TryPrefix(bool shorter)
        {
            var prefix = new Proof(world, nativeWidth)
            {
                AliasCase = AliasCase, RecursivePeers = RecursivePeers, _loopPrefixSites = _inferredFailureSites,
                _ordinalTrial = _prefixStep != null,
                _removalTrial = _removals.Count != 0,
                _frequencyTrial = _frequencies.Count != 0,
                _singletonTrial = shorter && _s.BoundWideProducts,
                _twoStepTrial = shorter && !_s.BoundWideProducts,
                // Padded tables can be large even for a two-column run.
                // Bound row iterations without truncating quantified tables.
                _rollingTrial = !shorter && !_rollingRows && (HasThreeStepScan || _retryScanPrefix)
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
    }

    static bool IntegerArithmetic(Instruction x) => x.Code is Mul or Mul_ovf ||
        x.Code == ILOpCode.Call && x.Call is "System.Math::Min(Int32,Int32)Int32" or "System.Math::Max(Int32,Int32)Int32";

    // Derive loop boundaries and the entire write set before proposing
    // invariants. A caller accepting stores via extraBody must also
    // supply a checked write frame for the destination.
    static (Loop Loop, int Test, int Back)? ReadOnlyScan(List<Instruction> code, Func<Instruction, bool>? extraBody = null, bool flags = false)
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
            else if (!x.LoadsLocal && x.Argument < 0 && IntLiteral(x) == null && !(flags && x.Code == Ldelem_u1) &&
                x.Code is not (Nop or Ldelem_i4 or Add or Sub or Add_ovf or Sub_ovf or Div or Shr or Ret
                    or Ldlen or Conv_i4 or Dup or Neg or And or Or or Xor) &&
                !((i < t || x.Call == "System.String::get_Length()Int32") && extraBody?.Invoke(x) == true)) return null;
        }
        if (!loop.Modified.Contains((false, code[t].Local))) return null;
        loop.Body.AddRange(code.GetRange(h, t - h));
        return (loop, t, b);
    }

    List<Instruction>? ScanInstructions(Frame f, Val[] args, bool allowText = false, bool allowLocalArray = false)
        => CanScan(f, args, allowText, allowLocalArray) ? Instructions(f, annotated: false) : null;

    static bool CanScan(Frame f, Val[] args, bool allowText, bool allowLocalArray) =>
        f.LocalSlots.Length != 0 && !f.LocalRegion.Any(r => r >= 0) && !f.ArgRegion.Any(r => r >= 0) &&
        (args.Any(a => a.Span is { ElemBytes: 4, Length.K: null }) ||
         allowText && f.ArgSlots.Any(x => x.Kind == 't') ||
         allowLocalArray && f.LocalSlots.Any(x => x is { Type: "array", Elem: "Int32" }));

    bool WritesOnlyInt32Locals(Frame f, Loop loop) =>
        loop.Modified.All(x => !x.Arg && (uint)x.Slot < f.LocalSlots.Length &&
            f.LocalSlots[x.Slot] == ScalarSlot("Int32"));

    Dictionary<int, Loop>? ArrayScans(Frame f, Val[] args)
    {
        if (args.Any(x => x.Span is { ElemBytes: 1 }) && Bound == null &&
            !f.LocalRegion.Any(r => r >= 0) && !f.ArgRegion.Any(r => r >= 0) &&
            Instructions(f, false) is { } flags && flags.Any(x => x.Code == Ldelem_u1))
        {
            if (f.Method.M.IsFSharp) flags = JoinedComparison(flags) ?? flags;
            if (ReadOnlyScan(flags, flags: true) is { } flagScan && WritesOnlyInt32Locals(f, flagScan.Loop) &&
                ScanPredicate(f, flagScan.Loop, flags, flagScan.Test, flagScan.Back, flags: true) is { } flagFacts)
                return new() { [flagScan.Loop.Cut] = InferReadOnly(flagScan.Loop, flagFacts) };
        }
        if (ScanInstructions(f, args) is not { } code) return null;
        if (Bound == null && ProductScans(f, code) is { } products) return products;
        if (f.Method.M.IsFSharp && JoinedComparison(code) is { } joined &&
            ReadOnlyScan(joined) is { } guard && WritesOnlyInt32Locals(f, guard.Loop) &&
            ScanPredicate(f, guard.Loop, joined, guard.Test, guard.Back) is { } predicate)
            return new() { [guard.Loop.Cut] = InferReadOnly(guard.Loop, predicate) };
        if (ReadOnlyScan(code) is not { } scan) return PairScans(f, code) ?? WindowScans(f, code);
        var (loop, t, b) = scan;
        if (!WritesOnlyInt32Locals(f, loop)) return null;
        var candidate = OrderedTails(f, loop, code, t, b) ??
            OrderInference(f, loop, code, t, b) ?? ScanPredicate(f, loop, code, t, b);
        if (candidate == null) return null;

        return new() { [loop.Cut] = InferReadOnly(loop, candidate) };
    }

    readonly HashSet<(MethodRef Method, int Pc)> _inferredOrderMeasures = new();

    Loop InferReadOnly(Loop loop, Inference candidate) => TrackScan(loop, candidate);

    // Retry failures from entry with the original frame, including any
    // writable destination. A failed induction alone is inconclusive.
    Loop TrackScan(Loop loop, Inference candidate)
    {
        Val Generate(LoopFacts facts)
        {
            // Preserve the dependency on the arbitrary head. A short
            // retry starts at entry and never assumes the candidate.
            if (_loopPrefixSites != null)
            {
                candidate.Replay?.Invoke(facts);
                return Smt.Const(0, 64);
            }
            if (facts.Assuming)
            {
                _inferredOrderMeasures.Add((facts.Method, loop.Measure.Pc));
                foreach (var (_, slot) in loop.Modified)
                    _inferredOrderState.Add(facts.Head.Locals[slot].Smt);
            }
            int flag = loop.GuardSlot;
            if (flag >= 0) facts.Add(_s.Compare("=", facts.Head.Locals[flag], facts.Entry.Locals[flag]));
            return candidate.Generate(facts);
        }
        return loop with { Inferred = candidate with { Generate = Generate } };
    }

    // No calls, address-taking, hidden stores or extra back edges. All
    // assigned scalar slots must be forgotten at the arbitrary loop head.
    static bool ArrayLoopBody(List<Instruction> body, int test, bool allowMultiply = false)
    {
        foreach (var x in body)
        {
            if (x.Code.IsBranch())
            {
                if (x.Target <= x.Pc || x.Target > test) return false;
            }
            else if (!x.LoadsLocal && !x.StoresLocal && x.Argument < 0 && !(allowMultiply && x.Code is Mul or Mul_ovf) &&
                x.Code is not (ILOpCode.Dup or ILOpCode.Ldelem_i4 or ILOpCode.Stelem_i4 or
                    ILOpCode.Add or ILOpCode.Add_ovf or ILOpCode.Sub or ILOpCode.Sub_ovf) &&
                IntLiteral(x) == null) return false;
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
