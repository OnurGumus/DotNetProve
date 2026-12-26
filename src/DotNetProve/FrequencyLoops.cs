using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string SpanCount = "System.MemoryExtensions::Count(System.Span`1<!!0>,!!0)Int32`1";
    const string ReadOnlySpanCount = "System.MemoryExtensions::Count(System.ReadOnlySpan`1<!!0>,!!0)Int32`1";

    // A range predicate can call a static helper. The capture analysis
    // checks the same code outside the predicate, so both checks need
    // to recognize primitive reads. A custom Count can call user Equals.
    bool ReadOnlyProjection(Callee call, bool predicate)
    {
        if (call.HasThis) return false;
        bool primitive = call.MethodArgs is ["Int32" or "Char"];
        return call.Key switch
        {
            ArrayAsSpanFull or ArrayAsSpan => predicate || primitive && !UsesZeroCore(),
            StringAsSpan => predicate,
            AsReadOnlySpan => predicate || call.TypeArgs is ["Int32" or "Char"] && !UsesZeroCore(),
            SpanCount or ReadOnlySpanCount => primitive && (predicate || !UsesZeroCore()),
            "System.Math::Min(Int32,Int32)Int32" or "System.Math::Max(Int32,Int32)Int32" => !UsesZeroCore(),
            _ => false
        };
    }

    sealed record PrefixCount(SpanV Source, string Memory, Val Key, Val End);
    readonly List<PrefixCount> _prefixCounts = new();
    readonly List<PrefixCount> _fullCounts = new();
    readonly Dictionary<SpanV, (SpanV Array, Val Start)> _arraySlices = new();
    sealed record SliceCount(SpanV Source, string Memory, Val Key, Val Start, Val End, Val Count);
    readonly List<SliceCount> _sliceCounts = new();

    // Counts belong to an immutable memory version. Two different snapshots
    // need not agree, even when they came from the same array reference.
    readonly Dictionary<(string Memory, string Start, int Bytes, string Length), string> _frequencies = new();
    readonly Dictionary<(string Function, string Length, int First), string> _histograms = new();

    bool _frequencyTrial;

    string CountFunction(State st, SpanV source)
    {
        bool whole = source.Start.K == 0 && _regions[source.Mem].ArrayLen == source.Length;
        if (_indices.Count != 0 && source.Start.K == null)
            throw new Unsupported("frequency count on a quantified span with a variable origin");
        var key = (MemoryVersion(st.Mem, source.Mem), source.Start.Smt, source.ElemBytes, source.Length.Smt);
        if (!_frequencies.TryGetValue(key, out string? fn))
        {
            fn = "occurrences_" + _frequencies.Count;
            _frequencies.Add(key, fn);
            // A rolling retry bounds the input before entering a quantified
            // predicate. Its first Count can occur inside that predicate.
            bool shortInput = _frequencyTrial && _rollingTrial && whole && _inputArrays.Contains(source.Mem);
            if (shortInput || _indices.Count == 0 && (source.Length.K <= ExactItems ||
                _frequencyTrial && (source.Length.K == null || source.Length.K <= 32)))
            {
                // Small known spans are exact. Only on a failure retry
                // restrict symbolic inputs to two or three items.
                ulong n = source.Length.K ?? (shortInput ? 3UL : 2UL);
                if (source.Length.K == null && !shortInput)
                    _s.Defs.Append($"(assert (bvule {source.Length.Smt} (_ bv2 32)))\n");
                string count = "#x00000000";
                for (ulong j = 0; j < n; j++)
                {
                    Val k = Smt.Const(j, 32);
                    Val item = _s.Resize(ElementOf(st, source, k), 32, false);
                    string hit = $"(and (bvult {k.Smt} n) (= {item.Smt} v))";
                    count = $"(bvadd {count} (ite {hit} #x00000001 #x00000000))";
                }
                _s.Defs.Append($"(define-fun {fn} ((n (_ BitVec 32)) (v (_ BitVec 32))) (_ BitVec 32) {count})\n");
                return fn;
            }
            _s.Defs.Append($"(declare-fun {fn} ((_ BitVec 32) (_ BitVec 32)) (_ BitVec 32))\n");
            // A model of an unconstrained count alone is not a witness.
            _inferredOrderState.Add(fn);
        }
        return fn;
    }

    // The exact multiplicities are abstract, with the elementary bound
    // 0 <= count <= length. The empty prefix therefore has count zero.
    static string CountTerm(string fn, Val length, string value)
    {
        string count = $"({fn} {length.Smt} {value})";
        return $"(ite (bvule {count} {length.Smt}) {count} #x00000000)";
    }

    Val CountAt(State st, SpanV source, Val length, Val value) =>
        _s.Name(CountTerm(CountFunction(st, source), length, value.Smt), 32);

    string HistogramMemory(string fn, Val length, int first)
    {
        if (_histograms.TryGetValue((fn, length.Smt, first), out string? result)) return result;
        string key = $"(bvadd {Smt.Const(unchecked((uint)first), 32).Smt} ((_ extract 33 2) a))";
        string count = CountTerm(fn, length, key);
        string shift = "(concat #b000000000000000000000000000 ((_ extract 1 0) a) #b000)";
        return _histograms[(fn, length.Smt, first)] =
            _s.MemFn($"((_ extract 7 0) (bvlshr {count} {shift}))");
    }

    // All slices of the same array snapshot can share a prefix count.
    // Retain the elementary range bound even when the solver has no
    // recurrence connecting the two endpoints of an arbitrary slice.
    Val CountSpan(State st, SpanV span, Val value, Frame f, int pc)
    {
        UseSpan(st, span, f.Method, pc);
        Val key = _s.Resize(_s.Resize(value, 8 * span.ElemBytes, false), 32, false);
        Val end = span.Length;
        // Evaluate a short, fixed slice directly, even under a quantifier
        // or when the containing array has a symbolic length.
        if (end.K is <= ExactItems)
        {
            Val count = ZeroIndex;
            for (uint j = 0; j < end.K; j++)
            {
                Val item = _s.Resize(ElementOf(st, span, Smt.Const(j, 32)), 32, false);
                count = _s.Binary("bvadd", count, _s.FromCond(_s.Compare("=", item, key)));
            }
            return count;
        }
        RequireExactWitness("frequency counts");
        if (_arraySlices.TryGetValue(span, out var slice))
        {
            var (array, start) = slice;
            Val stop = _s.Binary("bvadd", start, end);
            Val difference = _s.Binary("bvsub", CountAt(st, array, stop, key), CountAt(st, array, start, key));
            Val count = _s.Ite(_s.Compare("bvule", difference, end), difference, ZeroIndex);
            if (_indices.Count == 0 && f.Method == _self)
                _sliceCounts.Add(new(array, MemoryVersion(st.Mem, array.Mem), key, start, stop, count));
            return count;
        }
        if (span.Start.K == 0 && _regions[span.Mem] is { ArrayOf: "UInt32", ArrayLen: { } length } && span.ElemBytes == 4)
        {
            span = span with { Length = length };
            // The safety of a prefix predicate can depend on the input
            // value at its boundary. Its free index for the safety check
            // is distinct from the witness used to refute the predicate.
            if (_indices.Count == 1 && end.Smt == _indices.Peek())
                _s.NoteAccess(end.Smt);
            if (_indices.Count == 0 && f.Method == _self)
                (end.Smt == length.Smt ? _fullCounts : _prefixCounts)
                    .Add(new(span, MemoryVersion(st.Mem, span.Mem), key, end));
        }
        return CountAt(st, span, end, key);
    }

    // A reference table asks for one key at a time. Check the written
    // prefix against the counts of the unchanged source before publishing
    // the same memory representation as the single-pass update.
    Inference? CountTable(Frame f, int i, List<Instruction> body, List<Instruction> test)
    {
        if (test is not [{ LoadsLocal: true } bound, { Code: Ldlen }, { Code: Conv_i4 }] ||
            body is not [{ LoadsLocal: true } table, { LoadsLocal: true } index, var input,
                { Code: ILOpCode.Call, Call: ArrayAsSpanFull or StringAsSpan } span, ..,
                { Code: ILOpCode.Call, Call: SpanCount or ReadOnlySpanCount }, { Code: Stelem_i4 }] ||
            input.Argument < 0 || table.Local != bound.Local || index.Local != i ||
            f.LocalSlots[table.Local].Elem != "Int32") return null;
        bool text = span.Call == StringAsSpan;
        if (text && f.Method.M.IsFSharp) body = body.Where(x => x.Code != Conv_i4).ToList();
        int end = body.Count - 2;
        if (text && body[--end].Code is not (Conv_u2 or Conv_ovf_u2)) return null;
        int keyStart = body[4] is { Code: ILOpCode.Call, Call: AsReadOnlySpan } ? 5 : 4;
        if (end <= keyStart) return null;
        int first;
        if (end == keyStart + 3 && IntLiteral(body[keyStart]) is int start &&
            body[keyStart + 1].LoadsLocal && body[keyStart + 1].Local == i &&
            body[keyStart + 2].Code is Add or Add_ovf) first = start;
        else if (body[keyStart].LoadsLocal && body[keyStart].Local == i &&
            SlotOffset(body, keyStart + 1, end - keyStart - 1) is int offset)
            first = offset;
        else return null;

        if (text ? f.ArgSlots[input.Argument].Kind != 't' : f.ArgSlots[input.Argument].Elem != "Int32") return null;
        bool Applicable(State st) => st.Locals[i].K == 0 && st.Args[input.Argument].Span is { } src &&
            Smt.NullOf(st.Args[input.Argument]).K == false && WholeArray(st.Locals[table.Local]) is int dst &&
            src.Mem != dst && st.Locals[table.Local].Span!.Length.K is ulong slots &&
            (nativeWidth != 16 || slots <= (ulong)short.MaxValue) &&
            (!text || first >= 0) && (long)first + (long)slots - 1 <= (text ? char.MaxValue : int.MaxValue);
        Val Generate(LoopFacts facts)
        {
            var head = facts.Head;
            var src = head.Args[input.Argument].Span!;
            var dst = head.Locals[table.Local].Span!;
            Val cursor = head.Locals[i];
            Val remaining = CounterFacts(facts, cursor, dst.Length, -1);
            var fn = CountFunction(head, src);
            facts.Add(facts.All(ZeroIndex, cursor, k =>
            {
                Val key = _s.Binary("bvadd", Smt.Const(unchecked((uint)first), 32), k);
                return _s.Compare("=", facts.At(head, dst, k), _s.Name(CountTerm(fn, src.Length, key.Smt), 32));
            }));
            return remaining;
        }
        void Complete(State exit)
        {
            var src = exit.Args[input.Argument].Span!;
            var dst = exit.Locals[table.Local].Span!;
            Oblige(exit, _s.Compare("=", exit.Locals[i], dst.Length), "incomplete count table", f.Method, body[^1].Pc);
            exit.Mem = exit.Mem.SetItem(dst.Mem, HistogramMemory(CountFunction(exit, src), src.Length, first));
            CountFunction(exit, dst);
        }
        // Even a two-item input can have thousands of candidate keys.
        // Execute the first store normally, including the framework calls.
        // The straight-line body above writes each slot exactly once and
        // never reads the table. For a short retry the source counts are
        // exact, so the rest of the stores have this same pointwise form.
        void Replay(LoopFacts facts)
        {
            var head = facts.Head;
            if (!_frequencyTrial || head.Locals[i].K != 1 ||
                first == int.MinValue || head.Args[input.Argument].Span!.Length.K > 32) return;
            head.Locals[i] = head.Locals[table.Local].Span!.Length;
            Complete(head);
        }
        return new(Generate, table.Local, Applicable, LocalDestination: true, OnExit: Complete, Replay: Replay);
    }

    Inference? HistogramScan(Frame f, Loop loop, int i, List<Instruction> body, List<Instruction> test)
    {
        // A slot can be held in a local and read twice, or addressed once.
        if (f.Method.M.IsFSharp) body = body.Where(x => x.Code != Conv_i4).ToList();
        int start = 1, end = body.Count - 6;
        if (body is [_, _, _, .., { StoresLocal: true } slot, _, { LoadsLocal: true } a,
                _, { LoadsLocal: true } b, { Code: Ldelem_i4 }, _, { Code: Add or Add_ovf }, { Code: Stelem_i4 }] &&
            slot.Local == a.Local && a.Local == b.Local && body[^8].Argument == body[^6].Argument)
        {
            start = 0;
            end = body.Count - 9;
            loop.Modified.Add((false, slot.Local));
        }
        else if (body is not [_, _, _, _, .., { Code: Ldelema }, { Code: Dup }, { Code: Ldind_i4 },
                _, { Code: Add or Add_ovf }, { Code: Stind_i4 }]) return null;
        var dest = start == 0 ? body[^8] : body[0];
        var input = body[start];
        var load = body[start + 2];
        if (input.Argument < 0 || dest.Argument < 0 || !body[start + 1].LoadsLocal ||
            body[start + 1].Local != i || IntLiteral(body[^3]) == null ||
            SlotOffset(body, start + 3, end - start - 3) is not int offset || offset == int.MinValue) return null;
        int first = -offset;
        bool text = load.Call == "System.String::get_Chars(Int32)Char";
        if (text ? test is not [_, { Call: "System.String::get_Length()Int32" }] :
            load.Code != Ldelem_i4 || test is not [_, { Code: Ldlen }, { Code: Conv_i4 }]) return null;
        if (test[0].Argument != input.Argument) return null;
        if (text && (load.Code is not (ILOpCode.Call or Callvirt) ||
            test[1].Code is not (ILOpCode.Call or Callvirt) ||
            !PureAnnotation(f.Method.M, load) || !PureAnnotation(f.Method.M, test[1]))) return null;
        if (text && (first < 0 || first > char.MaxValue)) return null;
        bool Applicable(State st) =>
            st.Locals[i].K == 0 && st.Args[input.Argument].Span is { } source &&
            Smt.NullOf(st.Args[input.Argument]).K == false &&
            WholeArray(st.Args[dest.Argument]) is int dst && dst != source.Mem &&
            _regions[dst].ArrayOf == "UInt32" && MemoryVersion(st.Mem, dst) == ZeroMem() &&
            st.Args[dest.Argument].Span!.Length.K is ulong slots &&
            (long)first + (long)slots - 1 <= int.MaxValue;

        State? prior = null, entry = null;
        Val Generate(LoopFacts facts)
        {
            var head = facts.Head;
            if (!ReferenceEquals(entry, facts.Entry))
            {
                entry = facts.Entry;
                prior = null;
            }
            var src = head.Args[input.Argument].Span!;
            var dst = head.Args[dest.Argument].Span!;
            Val index = head.Locals[i];
            Val remaining = CounterFacts(facts, index, src.Length, -1);
            if (facts.Assuming)
            {
                // Replace the forgotten destination by the proposed histogram
                // of this prefix. The write frame still checks every store.
                string memory = HistogramMemory(CountFunction(head, src), index, first);
                head.Mem = head.Mem.SetItem(dst.Mem, memory);
                prior = head.Fork(head.Pc, head.Path);
            }
            else if (prior != null)
            {
                // One arbitrary slot suffices. No implementation instruction
                // can observe it. All other slots must remain unchanged.
                Val before = prior.Locals[i];
                Val element = _s.Resize(facts.At(prior, src, before), 32, false);
                Val slot = _s.Binary("bvsub", element, Smt.Const(unchecked((uint)first), 32));
                facts.Add(_s.Compare("=", index, _s.Binary("bvadd", before, Smt.Const(1, 32))));
                facts.Add(facts.All(ZeroIndex, dst.Length, k =>
                {
                    Val delta = _s.FromCond(_s.Compare("=", k, slot));
                    Val updated = _s.Binary("bvadd", facts.At(prior, dst, k), delta);
                    return _s.Compare("=", facts.At(head, dst, k), updated);
                }));
            }
            else facts.Add(_s.Compare("=", index, ZeroIndex));
            return remaining;
        }

        void Complete(State exit)
        {
            var src = exit.Args[input.Argument].Span!;
            var dst = exit.Args[dest.Argument].Span!;
            Oblige(exit, _s.Compare("=", exit.Locals[i], src.Length), "incomplete histogram", f.Method, loop.Exit);
            exit.Mem = exit.Mem.SetItem(dst.Mem, HistogramMemory(CountFunction(exit, src), src.Length, first));
        }
        return new(Generate, dest.Argument, Applicable, OnExit: Complete);
    }

    Inference? CountScan(Loop loop, int i, List<Instruction> body, List<Instruction> test)
    {
        if (body is not [var input, { LoadsLocal: true } cursor, { Code: Ldelem_i4 }, var value,
                { Code: Bne_un or Bne_un_s or Beq or Beq_s } skip, { LoadsLocal: true } total,
                var amount, { Code: Add or Add_ovf }, { StoresLocal: true } store] ||
            test is not [var source, { Code: Ldlen }, { Code: Conv_i4 }] || source.Argument != input.Argument ||
            cursor.Local != i || input.Argument < 0 || value.Argument < 0 || total.Local != store.Local ||
            total.Local == i || IntLiteral(amount) == null || skip.Target < store.End || skip.Target > loop.Test) return null;
        loop.Modified.Add((false, total.Local));
        bool Applicable(State st) => WholeArray(st.Args[input.Argument]) is int id &&
            _regions[id].ArrayOf == "UInt32" && Smt.NullOf(st.Args[input.Argument]).K == false;

        Val Generate(LoopFacts facts)
        {
            var head = facts.Head;
            var src = head.Args[input.Argument].Span!;
            Val index = head.Locals[i], key = head.Args[value.Argument], sum = head.Locals[total.Local];
            Val remaining = CounterFacts(facts, index, src.Length, -1);
            facts.Add(_s.Compare("=", sum, OccurrenceStep(facts, head, src, index, key)));
            return remaining;
        }
        return new(Generate, Applicable: Applicable, ReadOnly: true);
    }

    // For in-place scans, read from the snapshot taken before any writes.
    Val OccurrenceStep(LoopFacts facts, State snapshot, SpanV src, Val index, Val key) =>
        PrefixStep(facts, snapshot, src, index, end => CountAt(snapshot, src, end, key),
            (_, item) => _s.Compare("=", item, key));

    Inference? StableCompaction(Loop loop, int i, List<Instruction> body, List<Instruction> test)
    {
        if (_prefixCounts.Count == 0 || test is not [var input, { Code: Ldlen }, { Code: Conv_i4 }] ||
            input.Argument < 0 || body is not [.., { LoadsLocal: true } cursor, { Code: Ldc_i4_1 },
                { Code: Add or Add_ovf }, { StoresLocal: true } store] ||
            cursor.Local == i || cursor.Local != store.Local || !body.Any(x => x.Code == Stelem_i4) ||
            body.Any(x => x.StoresLocal && x.Local != cursor.Local) || !ArrayLoopBody(body, loop.Test)) return null;

        loop.Modified.Add((false, cursor.Local));
        PrefixCount? Observation(State entry) => _prefixCounts.Find(p =>
            p.Source == entry.Args[input.Argument].Span && p.Memory == MemoryVersion(entry.Mem, p.Source.Mem));
        bool Applicable(State entry) => entry.Locals[i].K == 0 &&
            Smt.NullOf(entry.Args[input.Argument]).K == false && Observation(entry) != null;

        Val Generate(LoopFacts facts)
        {
            State head = facts.Head, entry = facts.Entry;
            var (src, _, key, k) = Observation(entry)!;
            Val read = head.Locals[i], write = head.Locals[cursor.Local];
            Val remaining = CounterFacts(facts, read, src.Length, -1);
            Cond Eq(Val a, Val b) => _s.Compare("=", a, b);
            Val At(State state, Val j) => facts.At(state, src, j);

            // The cursor counts survivors. Future iterations must still see
            // the original input, even after a move clears its source slot.
            facts.Add(_s.Compare("bvule", write, read));
            facts.Add(Eq(write, _s.Binary("bvsub", read, OccurrenceStep(facts, entry, src, read, key))));
            facts.Add(facts.All(read, src.Length, j => Eq(At(head, j), At(entry, j))));

            // Check one arbitrary output slot in the gap, and follow one
            // original occurrence to its exact position among the survivors.
            Val rank = _s.Binary("bvsub", k, CountAt(entry, src, k, key));
            Val original = At(entry, k);
            Cond pending = _s.Compare("bvule", read, k);
            facts.Add(_s.Or(pending, _s.Or(_s.Compare("bvult", k, write), Eq(At(head, k), key))));
            facts.Add(_s.Or(pending, _s.Or(Eq(original, key),
                _s.And(_s.Compare("bvult", rank, write), Eq(At(head, rank), original)))));
            return remaining;
        }
        return new(Generate, input.Argument, Applicable);
    }

    Inference? FrequencyComparison(Loop loop, int i, List<Instruction> body, List<Instruction> test)
    {
        if (body is not [.., { Code: Beq or Beq_s } branch, var literal, var ret] ||
            (loop.GuardSlot < 0 ? ret.Code != Ret || branch.Target != ret.End :
                !ret.StoresLocal || ret.Local != loop.GuardSlot || branch.Target < ret.End || branch.Target > loop.Test) ||
            IntLiteral(literal) == null) return null;
        bool support = body.Count == 13 && body is [{ LoadsLocal: true }, { LoadsLocal: true }, { Code: Ldelem_i4 }, { Code: Ldc_i4_0 }, { Code: Ceq },
            { LoadsLocal: true }, { LoadsLocal: true }, { Code: Ldelem_i4 }, { Code: Ldc_i4_0 }, { Code: Ceq }, ..];
        if (!support && body is not [{ LoadsLocal: true }, { LoadsLocal: true }, { Code: ILOpCode.Call },
            { LoadsLocal: true }, { LoadsLocal: true }, { Code: ILOpCode.Call }, _, _, _]) return null;
        int a = body[0].Local, b = body[support ? 5 : 3].Local;
        if (support ? test is not [{ LoadsLocal: true }, { Code: Ldlen }, { Code: Conv_i4 }] :
            test is not [{ LoadsLocal: true }]) return null;
        bool Applicable(State st) => st.Locals[a].Span is { ElemBytes: 4 } && st.Locals[b].Span is { ElemBytes: 4 } &&
            (support ? test[0].Local == a : st.Locals[test[0].Local].Width == 32);
        Val Generate(LoopFacts facts)
        {
            var head = facts.Head;
            var x = head.Locals[a].Span!;
            var y = head.Locals[b].Span!;
            Val index = head.Locals[i], bound = support ? x.Length : head.Locals[test[0].Local];
            Val remaining = CounterFacts(facts, index, bound, -1);
            // The first differing frequency is a witness against a universal
            // comparison even though the program never uses it as an index.
            if (facts.Assuming) _s.NoteAccess(index.Smt);
            facts.Add(facts.All(ZeroIndex, index, k =>
            {
                Val Term(SpanV src) => support ? _s.FromCond(_s.NonZero(facts.At(head, src, k))) :
                    CountAt(head, src, src.Length, k);
                return _s.Compare("=", Term(x), Term(y));
            }));
            return remaining;
        }
        return new(Generate, Applicable: Applicable, ReadOnly: true);
    }

    // A table of first owners is a partial inverse of the processed
    // counts. Check both directions: each claim is real and no previous
    // claim can be overwritten without losing its inverse.
    Inference? FrequencyOwners(Loop loop, int i, List<Instruction> body, List<Instruction> test)
    {
        if (loop.GuardSlot >= 0 && body is [.., { Code: Ldc_i4_0 }, { StoresLocal: true } set,
                { Code: Br or Br_s } jump, _, _, _, _, _, _] && set.Local == loop.GuardSlot && jump.Target <= loop.Test)
            body.RemoveAt(body.Count - 7);
        if (test is not [{ LoadsLocal: true } source, { Code: Ldlen }, { Code: Conv_i4 }] ||
            body is not [{ LoadsLocal: true } counts, { LoadsLocal: true }, { Code: Ldelem_i4 }, { StoresLocal: true } value,
                { LoadsLocal: true }, { Code: Brfalse or Brfalse_s } absent,
                { LoadsLocal: true } owner, { LoadsLocal: true }, { Code: Ldelem_i4 }, { Code: Brfalse or Brfalse_s } free,
                { Code: Ldc_i4_0 }, var stop, { LoadsLocal: true } dest, { LoadsLocal: true }, { LoadsLocal: true },
                { Code: Ldc_i4_1 }, { Code: Add or Add_ovf }, { Code: Stelem_i4 } write] ||
            counts.Local != source.Local || owner.Local != dest.Local || (loop.GuardSlot < 0 ? stop.Code != Ret || absent.Target != write.End :
                !stop.StoresLocal || stop.Local != loop.GuardSlot || absent.Target < write.End || absent.Target > loop.Test) ||
            free.Target != dest.Pc || value.Local == i) return null;
        loop.Modified.Add((false, value.Local));
        bool Applicable(State st) =>
            WholeArray(st.Locals[source.Local]) is int src && WholeArray(st.Locals[owner.Local]) is int dst &&
            src != dst && _regions[src].ArrayOf == "UInt32" && _regions[dst].ArrayOf == "UInt32";

        Val Generate(LoopFacts facts)
        {
            var head = facts.Head;
            var a = head.Locals[source.Local].Span!;
            var b = head.Locals[owner.Local].Span!;
            Val index = head.Locals[i], one = Smt.Const(1, 32);
            Val remaining = CounterFacts(facts, index, a.Length, -1);
            if (facts.Assuming)
            {
                // Instantiate the nested comparison at the two slots implicated
                // by a failed lookup, and the inverse at their shared frequency.
                Val count = facts.At(head, a, index);
                Val previous = _s.Binary("bvsub", facts.At(head, b, count), one);
                _pairIndices.Add((index.Smt, previous.Smt));
                _pairIndices.Add((index.Smt, count.Smt));
            }
            facts.Add(facts.All(one, b.Length, k =>
            {
                Val claimed = facts.At(head, b, k);
                Val slot = _s.Binary("bvsub", claimed, one);
                return _s.Or(_s.Not(_s.NonZero(claimed)), _s.And(_s.Compare("bvult", slot, index),
                    _s.Compare("=", facts.At(head, a, slot), k)));
            }));
            facts.Add(facts.All(ZeroIndex, index, slot =>
            {
                Val count = facts.At(head, a, slot);
                return _s.Or(_s.Not(_s.NonZero(count)), _s.And(_s.Compare("bvult", count, b.Length),
                    _s.Compare("=", facts.At(head, b, count), _s.Binary("bvadd", slot, one))));
            }));
            return remaining;
        }
        return new(Generate, owner.Local, Applicable, LocalDestination: true);
    }
}
