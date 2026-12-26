using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed record WindowScan(SpanV Source, Val Width, string? Memory, Func<Val, Val> Weight, ScoreOrder Order);
    WindowScan? _windowScan;

    // Every suffix of at most width items lies between zero and width
    // times one of its extremes. First check the product independently
    // for an arbitrary index. Do not restrict the proof to safe inputs.
    Val WindowProduct(State st, SpanV input, Val width, Val index)
    {
        _s.NoteAccess(index.Smt);
        return _s.Binary("bvmul", _s.Resize(width, 64, false),
            _s.Resize(ElementOf(st, input, index), 64, true));
    }

    int _windowIndices;
    void CheckWindowSum(State st, Frame f, int pc, WindowRange windows)
    {
        var (input, width, memory) = windows;
        if (memory != MemoryVersion(st.Mem, input.Mem))
            throw new Unsupported("score windows before modifying the input");
        Val index = _s.Fresh($"windowItem{_windowIndices++}", 32);
        Val product = WindowProduct(st, input, width, index);
        var line = st.Fork(pc, _s.And(st.Path, _s.Compare("bvult", index, input.Length)));
        Oblige(line, _s.Compare("=", product, _s.Resize(_s.Resize(product, 32, false), 64, true)),
            "cannot bound every window sum against overflow", f.Method, pc);
    }

    void StartWindowScan(State st, WindowScores source, ScoreOrder order)
    {
        var (input, width, memory) = source.Windows;
        if (memory != null && memory != MemoryVersion(st.Mem, input.Mem))
            throw new Unsupported("reduce window sums before modifying the input");
        var window = new WindowScan(input, width, memory, source.Weight, order);
        if (input.Length.K is ulong n && n <= ExactScoreLength && width.K is ulong size && size > 0 && size <= n)
        {
            IEnumerable<Val> AllWindows()
            {
                for (ulong end = size; end <= n; end++)
                {
                    Val total = ZeroIndex;
                    for (ulong i = end - size; i < end; i++)
                        total = _s.Binary("bvadd", total, WindowItem(st, window, Smt.Const(i, 32)));
                    yield return total;
                }
            }
            st.Stack.Add(order.Reduce(AllWindows()));
            return;
        }
        if (_windowScan != null) throw new Unsupported("reduce one symbolic window score source before the scan");
        _windowScan = window;
        if (_loopPrefixSites != null)
        {
            // A failure retry evaluates the spec independently by enumerating
            // the complete windows. No abstract scores enter the witness.
            st.Path = _s.And(st.Path, _s.Compare("bvule", input.Length, Smt.Const(2, 32)));
            Val first = WindowItem(st, window, ZeroIndex), second = WindowItem(st, window, OneIndex);
            Val single = _s.Ite(_s.Compare("=", input.Length, OneIndex), first, order.Pick(first, second));
            st.Stack.Add(_s.Ite(_s.Compare("=", width, OneIndex), single, _s.Binary("bvadd", first, second)));
            return;
        }

        // One pair of functions for this input snapshot, width and scoring rule.
        // Keep all interpretations consistent with the base and step below.
        foreach (string name in new[] { "suffix_score", "window_best" })
        {
            _s.Defs.Append($"(declare-fun {name} ((_ BitVec 32)) (_ BitVec 32))\n");
            _inferredOrderState.Add(name);
        }
        st.Stack.Add(WindowPrefix(window, input.Length).Best);
    }

    Val WindowItem(State st, WindowScan window, Val index) =>
        window.Weight(ElementOf(st, window.Source, index));

    // At exclusive end e the suffix has length min(e, width). There is no
    // complete window before width. Seed the fold at the opposite bound.
    (Val Total, Val Best) WindowPrefix(WindowScan window, Val end)
    {
        Val Bounded(string name, Val limit)
        {
            Val value = _s.Name($"({name} {end.Smt})", 32);
            return _s.Ite(_s.Compare("bvule", value, limit), value, ZeroIndex);
        }
        Cond partial = _s.Compare("bvult", end, window.Width);
        if (window.Memory != null)
        {
            Val seed = Smt.Const(window.Order.Minimum ? int.MaxValue : 0x80000000u, 32);
            Val total = _s.Name($"(suffix_score {end.Smt})", 32);
            Val best = _s.Name($"(window_best {end.Smt})", 32);
            return (_s.Ite(_s.NonZero(end), total, ZeroIndex), _s.Ite(partial, seed, best));
        }
        return (Bounded("suffix_score", _s.Ite(partial, end, window.Width)),
            _s.Ite(partial, window.Order.Minimum ? window.Width : ZeroIndex, Bounded("window_best", window.Width)));
    }

    // Recognize a running total and a best-so-far assignment. The actual
    // loads, guards and updates are all checked by ProveLoop.
    Inference? RollingScore(Frame f, Loop loop, int i, List<Instruction> body, List<Instruction> test)
    {
        if (_windowScan is not { } window || test.Count == 0) return null;
        bool numeric = window.Memory != null;
        if (numeric ? test is not [_, { Code: Ldlen }, { Code: Conv_i4 }] :
            test is not [_, { Call: "System.String::get_Length()Int32" } length] || !PureAnnotation(f.Method.M, length))
            return null;
        int input = test[0].Argument;
        if (input < 0 ||
            body is not [.., { LoadsLocal: true } totalSlot, { StoresLocal: true } best] ||
            totalSlot.Local == best.Local || totalSlot.Local == i || best.Local == i) return null;
        foreach (var x in body)
        {
            if (x.StoresLocal)
            {
                // The outgoing value can have its own temporary. Forget
                // every assigned local, even those absent from the invariant.
                if (x.Local == i || !numeric && x.Local != totalSlot.Local && x.Local != best.Local) return null;
                loop.Modified.Add((false, x.Local));
            }
            else if (x.Code.IsBranch())
            {
                if (x.Target <= x.Pc || x.Target > loop.Test) return null;
            }
            else if (!x.LoadsLocal && x.Argument < 0 && IntLiteral(x) == null &&
                !(numeric ? x.Code == Ldelem_i4 : x.Code is ILOpCode.Call or Callvirt or Ldstr) &&
                x.Code is not (Add or Add_ovf or Sub or Sub_ovf or Ceq or Clt or Cgt))
                return null;
        }
        if (!loop.Modified.Contains((false, totalSlot.Local))) return null;

        bool Applicable(State st) => st.Args[input].Span == window.Source && st.Locals[i].K == 0 &&
            (!numeric || MemoryVersion(st.Mem, window.Source.Mem) == window.Memory);
        Val Generate(LoopFacts facts)
        {
            State head = facts.Head;
            Val end = head.Locals[i], width = window.Width;
            Val remaining = CounterFacts(facts, end, window.Source.Length, -1);
            var current = WindowPrefix(window, end);
            facts.Add(_s.Compare("=", head.Locals[totalSlot.Local], current.Total));
            facts.Add(_s.Compare("=", head.Locals[best.Local], current.Best));
            if (facts.Assuming)
            {
                if (numeric)
                {
                    // The extreme item is a witness, never a restriction on
                    // the caller. The actual suffix always has such a bound.
                    Val at = _s.Fresh($"windowBound{_windowIndices++}", 32);
                    Val limit = WindowProduct(head, window.Source, width, at);
                    Val total = _s.Resize(current.Total, 64, true);
                    facts.Add(_s.Compare("bvult", at, window.Source.Length));
                    facts.Add(_s.Or(
                        _s.And(_s.Compare("bvsge", current.Total, ZeroIndex), _s.Compare("bvsle", total, limit)),
                        _s.And(_s.Compare("bvsle", current.Total, ZeroIndex), _s.Compare("bvsge", total, limit))));
                }
                // The next suffix drops the oldest item exactly when
                // the old suffix was full. At most one new full window exists.
                Val nextEnd = _s.Binary("bvadd", end, OneIndex);
                Val entering = WindowItem(head, window, end);
                Val leaving = WindowItem(head, window, _s.Binary("bvsub", end, width));
                Val sum = _s.Binary("bvadd", current.Total, entering);
                Val updated = _s.Ite(_s.Compare("bvult", end, width), sum, _s.Binary("bvsub", sum, leaving));
                Val bestScore = _s.Ite(_s.Compare("bvuge", nextEnd, width),
                    window.Order.Pick(current.Best, updated), current.Best);
                var next = WindowPrefix(window, nextEnd);
                Cond recurrence = _s.And(_s.Compare("=", next.Total, updated),
                    _s.Compare("=", next.Best, bestScore));
                head.Path = _s.And(head.Path, _s.Or(_s.Compare("=", end, window.Source.Length), recurrence));
            }
            return remaining;
        }
        return new(Generate, Applicable: Applicable, ReadOnly: true);
    }
}
