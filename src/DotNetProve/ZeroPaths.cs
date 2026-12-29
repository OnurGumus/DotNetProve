sealed partial class Proof
{
    Cond? _zeroBackslashes;

    // Zero's FileSystem.System is a cached runtime choice. Check both
    // separator conventions and keep that choice stable between calls.
    bool ZeroCombine(Callee c, State st, Frame f, int pc, out bool dies)
    {
        dies = false;
        if (c.Key != "Path::Combine(String,String)String" || c.HasThis ||
            !ZeroLoanMember(c, "BflatLib")) return false;
        var left = st.Stack[^2];
        var right = st.Stack[^1];
        st.Stack.RemoveRange(st.Stack.Count - 2, 2);
        foreach (var part in new[] { left, right })
            StringThrows(st, _s.Not(Smt.NullOf(part)), "combines a null path", f, pc, "System.ArgumentNullException");
        if (st.Path.K == false || Allocates(st, "calls Path::Combine", f, pc)) return dies = true;
        if (left.Span is not { ElemBytes: 2 } a || right.Span is not { ElemBytes: 2 } b)
            throw new Unsupported("non-string path");
        var windows = _zeroBackslashes ??= _s.NonZero(_s.Fresh("zero_backslashes", 1));
        Cond Is(Val ch, char value) => _s.Compare("=", ch, Smt.Const(value, 16));
        Cond Separator(Val ch) => _s.Or(Is(ch, '/'), _s.And(windows, Is(ch, '\\')));

        // RootLength is positive for a separator or (on drive systems)
        // an ASCII drive letter and colon. UNC details only change its size.
        var first = ElementOf(st, b, ZeroIndex);
        var drive = _s.And(windows, _s.And(_s.Compare("bvugt", b.Length, OneIndex),
            _s.And(InRanges(first, [('A', 'Z'), ('a', 'z')]), Is(ElementOf(st, b, OneIndex), ':'))));
        var rooted = _s.And(_s.NonZero(b.Length), _s.Or(Separator(first), drive));
        var prefix = _s.Ite(rooted, ZeroIndex, a.Length);
        var add = _s.And(_s.And(_s.NonZero(prefix), _s.NonZero(b.Length)),
            _s.Not(Separator(ElementOf(st, a, _s.Binary("bvsub", prefix, OneIndex)))));
        var start = _s.Binary("bvadd", prefix, _s.FromCond(add));
        var length = _s.Binary("bvadd", start, b.Length);
        // PathBounds.JoinedLength returns -1 beyond this character limit.
        StringThrows(st, _s.Compare("bvule", length, Smt.Const(0x3fff_ffff, 32)),
            "combined path is too long", f, pc, "System.OutOfMemoryException");
        var before = ScaledBytes(prefix, 2).Smt;
        var after = ScaledBytes(start, 2).Smt;
        var separator = $"(ite (= a {before}) (ite {windows.Smt} #x5c #x2f) #x00)";
        var x = $"({MemoryVersion(st.Mem, a.Mem)} (bvadd {a.Start.Smt} a))";
        var y = $"({MemoryVersion(st.Mem, b.Mem)} (bvadd {b.Start.Smt} (bvsub a {after})))";
        string bytes = _s.MemFn($"(ite (bvult a {before}) {x} (ite (bvult a {after}) {separator} {y}))");
        st.Stack.Add(StringFromBytes("a combined path", length, bytes));
        return true;
    }
}
