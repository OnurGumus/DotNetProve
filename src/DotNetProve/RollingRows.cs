using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // Unlike arbitrary nested loops, both row loops have a replay
    // path that executes a short prefix without assuming any facts.
    bool _rollingRows;
    bool HasNestedLoops => _nestedLoops || _rollingRows;

    // A flat table in the spec can describe every state of a rolling row.
    // Look for a constant scale in its indexing arithmetic. This is only
    // a candidate layout. Check every match against the caller's table.
    int ReferenceStride(Frame spec)
    {
        if (Instructions(spec, false) is not { } code) return 0;
        int stride = 0;
        for (int i = 0; i < code.Count; i++)
        {
            if (code[i].Code is not (Mul or Mul_ovf)) continue;
            // A captured array adds an ldfld between the scale and the length.
            for (int j = i - 1; j >= Math.Max(0, i - 5); j--)
            {
                if (IntLiteral(code[j]) is not int n || n < 2 || (n & (n - 1)) != 0) continue;
                if (stride != 0 && stride != n) return 0;
                stride = n;
            }
        }
        return stride;
    }

    sealed record RowLoop(Loop Loop, int Index, int Header, int Test, int Back);

    Dictionary<int, Loop>? RollingRows(Frame f, Val[] args)
    {
        if (Bound != null || f.Root || _referenceFrame == null || _s.Quantifiers.Count == 0 ||
            _referenceInputs is not [{ ElemBytes: 4 } table] ||
            f.LocalRegion.Any(r => r >= 0) || f.ArgRegion.Any(r => r >= 0) ||
            f.LocalSlots.Count(x => x is { Type: "array", Elem: "Int32" }) != 1 ||
            Instructions(f, false) is not { } code) return null;
        int row = Array.FindIndex(f.LocalSlots, x => x is { Type: "array", Elem: "Int32" });
        var backs = code.FindAll(x => x.Target >= 0 && x.Target < x.Pc);
        if (backs.Count is not (2 or 3) || code.Count(x => x.Code.IsBranch()) != 2 * backs.Count)
            return null;

        // Each loop has just its entry jump and final comparison. All
        // stores to locals in a child also belong to its parent's frame.
        RowLoop? Read(Instruction back, int start)
        {
            int b = code.IndexOf(back), h = code.FindIndex(x => x.Pc == back.Target);
            if (h < 3 || code[h - 1].Code is not (Br or Br_s) ||
                back.Code is not (Blt or Blt_s or Ble or Ble_s)) return null;
            int t = code.FindIndex(x => x.Pc == code[h - 1].Target);
            if (t < h + 4 || t >= b || !code[t].LoadsLocal) return null;
            int i = code[t].Local;
            if (IntLiteral(code[h - 3]) != start || !code[h - 2].StoresLocal || code[h - 2].Local != i ||
                !code[t - 4].LoadsLocal || code[t - 4].Local != i || IntLiteral(code[t - 3]) != 1 ||
                code[t - 2].Code is not (Add or Add_ovf) || !code[t - 1].StoresLocal || code[t - 1].Local != i)
                return null;
            var loop = new Loop(back.Target, code[h - 1], code[t].Pc, back.End, -1);
            loop.Body.AddRange(code.GetRange(h, t - h));
            foreach (var x in loop.Body)
            {
                if (x.StoresLocal) loop.Modified.Add((false, x.Local));
                else if (!x.LoadsLocal && x.Argument < 0 && IntLiteral(x) == null && !x.Code.IsBranch() &&
                    x.Code is not (Ldelem_i4 or Stelem_i4 or Ldelema or Dup or Ldind_i4 or Stind_i4 or
                        Add or Sub or Add_ovf or Sub_ovf or And or Or or Xor or Ceq or Call or Callvirt or Nop or Ldlen or Conv_i4)) return null;
            }
            if (!WritesOnlyInt32Locals(f, loop)) return null;
            return new(loop, i, h, t, b);
        }

        if (Read(backs[^1], 1) is not { } outer || Read(backs[^2], 1) is not { } inner ||
            outer.Header > inner.Header - 3 || inner.Back >= outer.Test - 4 ||
            inner.Loop.Modified.Contains((false, outer.Index))) return null;
        RowLoop? init = backs.Count == 3 ? Read(backs[0], 0) : null;
        if (backs.Count == 3 && (init == null || init.Back >= outer.Header - 3)) return null;
        int pitch = ReferenceStride(_referenceFrame);
        if (pitch == 0) return null;

        bool ReadOnlyCall(Instruction x, bool lengthOnly)
        {
            if (x.Code is not (Call or Callvirt)) return false;
            var call = world.Resolve(f.Method.M, MetadataTokens.EntityHandle(x.Operand));
            if (call.Key == "System.String::get_Length()Int32" ||
                !lengthOnly && call.Key == "System.String::get_Chars(Int32)Char")
                return PureAnnotation(f.Method.M, x with { Call = call.Key });
            return !lengthOnly && !call.HasThis && call.Def is { } fn && DirectHelper(call) &&
                call.Sig.ReturnType == "Int32" && call.Sig.ParameterTypes.All(t => t is "Int32" or "Boolean") &&
                !WritesMemory(fn);
        }
        if (outer.Loop.Body.Any(x => x.Code is Call or Callvirt && !ReadOnlyCall(x, false)) ||
            init != null && init.Loop.Body.Any(x => x.Code is Call or Callvirt)) return null;

        // Only ordinary integer arguments, row lengths and string lengths
        // may feed the guards. ProveLoop evaluates the actual guards.
        bool Guard(RowLoop scan)
        {
            var bound = code[scan.Test + 1];
            int arg = bound.Argument;
            return (scan.Back - scan.Test) switch
            {
                2 => (uint)arg < args.Length && f.ArgSlots[arg] == ScalarSlot("Int32"),
                3 => (uint)arg < args.Length && f.ArgSlots[arg].Kind == 't' && args[arg].Span != null &&
                    ReadOnlyCall(code[scan.Test + 2], true),
                4 => bound.LoadsLocal && bound.Local == row && code[scan.Test + 2].Code == Ldlen &&
                    code[scan.Test + 3].Code == Conv_i4,
                _ => false
            };
        }
        if (!Guard(outer) || !Guard(inner) || init != null && !Guard(init)) return null;
        int heightArg = code[outer.Test + 1].Argument;
        if (heightArg < 0) return null;
        var height = args[heightArg].Span?.Length ?? args[heightArg];
        bool inclusive = backs[^1].Code is Ble or Ble_s;
        int diagonal = -1;
        foreach (var (_, slot) in inner.Loop.Modified)
            if (slot != inner.Index && inner.Loop.Body.First(x => x.Local == slot).LoadsLocal)
            {
                if (diagonal >= 0) return null;
                diagonal = slot;
            }

        Val stride = Smt.Const((uint)pitch, 32), mask = Smt.Const((uint)pitch - 1, 32);
        Val Plus(Val a, Val b) => _s.Binary("bvadd", a, b);
        Val Minus(Val a, Val b) => _s.Binary("bvsub", a, b);
        Val Offset(Val i) => _s.Binary("bvmul", stride, i);
        Val Remaining(Val limit, Val index) => _s.Binary("bvsub", _s.Resize(limit, 64, true), _s.Resize(index, 64, true));

        Val Generate(LoopFacts facts, RowLoop scan)
        {
            var st = facts.Head;
            var buffer = st.Locals[row].Span!;
            Val width = buffer.Length, cursor = st.Locals[scan.Index];
            Val Cell(Val k) => facts.At(st, buffer, k);
            Val Expected(Val k) => facts.At(st, table, k);
            Cond Same(Val a, Val b) => _s.Compare("=", a, b);
            void Segment(Val lo, Val hi, Val delta) =>
                facts.Add(facts.All(lo, hi, k => Same(Cell(_s.Binary("bvand", k, mask)), Expected(Minus(k, delta)))));
            if (ReferenceEquals(scan, init))
            {
                facts.Add(_s.Compare("bvule", width, table.Length));
                Val measure = CounterFacts(facts, cursor, width, -1);
                facts.Add(facts.All(ZeroIndex, cursor, k => Same(Cell(k), Expected(k))));
                return measure;
            }
            facts.Add(_s.Compare("bvsge", cursor, OneIndex));
            if (ReferenceEquals(scan, outer))
            {
                Val end = inclusive ? Plus(height, OneIndex) : height;
                facts.Add(_s.Compare("bvsle", cursor, end));
                facts.Add(_s.Compare("bvule", OneIndex, width));
                facts.Add(_s.Compare("bvule", width, stride));
                // No wrapping offsets or missing last row, even if the
                // candidate scale came from unrelated arithmetic.
                Val last = Minus(end, OneIndex);
                facts.Add(_s.Compare("bvule", last, Smt.Const((uint)(int.MaxValue / pitch), 32)));
                facts.Add(_s.Compare("bvule", Plus(Offset(last), width), table.Length));
                Val previous = Offset(Minus(cursor, OneIndex));
                Segment(previous, Plus(previous, width), ZeroIndex);
                // Expose the last column directly at the outer exit.
                Val final = Minus(width, OneIndex);
                facts.Add(Same(Cell(final), Expected(Plus(previous, final))));
                return Remaining(end, cursor);
            }
            facts.Add(_s.Compare("bvsle", cursor, width));
            Val start = Offset(st.Locals[outer.Index]), split = Plus(start, cursor);
            Val above = Minus(split, stride), left = Minus(cursor, OneIndex);
            if (diagonal >= 0)
                facts.Add(Same(st.Locals[diagonal], Expected(Minus(above, OneIndex))));
            _s.NoteAccess(split.Smt);
            Segment(start, split, ZeroIndex);
            Segment(split, Plus(start, width), stride);
            facts.Add(Same(Cell(left), Expected(Minus(split, OneIndex))));
            facts.Add(_s.Or(Same(cursor, width), Same(Cell(cursor), Expected(above))));
            return Remaining(width, cursor);
        }

        bool Fresh(State st) => WholeArray(st.Locals[row]) is int dst && !_regions[dst].PreExisting && dst != table.Mem;
        Loop Attach(RowLoop scan) => TrackScan(scan.Loop, new(facts => Generate(facts, scan),
            row, Fresh, LocalDestination: true));
        var parent = Attach(outer);
        parent.Children.Add(inner.Loop.Cut, Attach(inner));
        _rollingRows = _retryScanPrefix = true;
        var loops = new Dictionary<int, Loop> { [parent.Cut] = parent };
        if (init != null) loops.Add(init.Loop.Cut, Attach(init));
        return loops;
    }
}
