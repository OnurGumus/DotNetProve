sealed partial class Proof
{
    const string WindowsMarker = "Prove::Windows(String,Int32)Prove/TextWindows";
    const string IntWindowsMarker = "Prove::Windows(Int32[],Int32)Prove/IntWindows";
    const string SumWindowsMarker = "Prove::Sum(Prove/IntWindows)Prove/Scores";
    const string CountWindowsMarker = "Prove::Count(Prove/TextWindows,String)Prove/Scores";
    const string MaxScores = "Prove::Max(Prove/Scores)Int32";
    const string MinScores = "Prove::Min(Prove/Scores)Int32";

    // Lower the combined marker to the same window source and reduction.
    const string MaxWindowCount = "Prove::MaxWindowCount(String,Int32,String)Int32";

    const int ExactScoreLength = 8;
    internal abstract record ScoreExpression;
    internal sealed record WindowRange(SpanV Source, Val Width, string? Memory = null) : ScoreExpression;
    internal sealed record WindowScores(WindowRange Windows, Func<Val, Val> Weight) : ScoreExpression;

    // Signed order is shared by the symbolic bounds, prefix updates and
    // exact evaluations. Keep the earlier candidate on equal scores.
    readonly record struct ScoreOrder(Smt Solver, bool Minimum)
    {
        public Cond Covers(Val best, Val candidate) =>
            Solver.Compare(Minimum ? "bvsle" : "bvsge", best, candidate);

        public Val Pick(Val best, Val candidate) => Solver.Ite(Covers(best, candidate), best, candidate);

        // A nonempty sequence needs no artificial seed (and no negation
        // of int.MinValue). Small concrete domains need no loop summary.
        public Val Reduce(IEnumerable<Val> scores) => scores.Aggregate(Pick);
    }

    void ScoreMarker(string key, State st, Frame f, int pc)
    {
        if (f.Method != _self || _indices.Count != 0)
            throw new Unsupported("use score markers in the proof method before the scan");
        RequireExactWitness("score reduction");
        Val Pop() { Val value = st.Stack[^1]; st.Stack.RemoveAt(st.Stack.Count - 1); return value; }
        void Push(ScoreExpression expression) => st.Stack.Add(new("scores", 0, null) { Scores = expression });

        WindowRange Windows()
        {
            Val width = Pop(), input = Pop();
            if (key == IntWindowsMarker)
            {
                if (WholeArray(input) is not int id || _regions[id].ArrayOf != "UInt32")
                    throw new Unsupported("expected an integer array for Windows");
                Oblige(st, _s.Not(Smt.NullOf(input)), "takes windows on null", f.Method, pc);
                Val length = ReadArrayLength(st, input, f, pc);
                Oblige(st, _s.And(_s.Compare("bvsgt", width, ZeroIndex), _s.Compare("bvsle", width, length)),
                    "window width must be positive and fit the array", f.Method, pc);
                return new(input.Span!, width, MemoryVersion(st.Mem, id));
            }
            if (input.Span is not { ElemBytes: 2 } text)
                throw new Unsupported("expected a string for Windows");
            Oblige(st, _s.Not(Smt.NullOf(input)), "counts a window on null", f.Method, pc);
            Oblige(st, _s.And(_s.Compare("bvsgt", width, ZeroIndex), _s.Compare("bvsle", width, text.Length)),
                "window width must be positive and fit the text", f.Method, pc);
            return new(text, width);
        }

        if (key is WindowsMarker or IntWindowsMarker)
        {
            Push(Windows());
            return;
        }
        if (key == SumWindowsMarker)
        {
            if (Pop().Scores is not WindowRange { Memory: not null } windows)
                throw new Unsupported("Sum requires integer windows");
            CheckWindowSum(st, f, pc, windows);
            Push(new WindowScores(windows, value => value));
            return;
        }
        if (key is CountWindowsMarker or MaxWindowCount)
        {
            if (LiteralText(Pop()) is not string set)
                throw new Unsupported("use a literal character set for window counts");
            var windows = key == MaxWindowCount ? Windows() : Pop().Scores as WindowRange
                ?? throw new Unsupported("Count requires text windows");
            if (windows.Memory != null) throw new Unsupported("Count requires text windows");
            Push(new WindowScores(windows, CharacterWeight(set)));
            if (key == CountWindowsMarker) return;
        }
        if (Pop().Scores is not WindowScores scores)
            throw new Unsupported("Min and Max require a nonempty score source");
        StartWindowScan(st, scores, new ScoreOrder(_s, key == MinScores));
    }
}
