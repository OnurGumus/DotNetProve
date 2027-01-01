// Propose a finite interval for a Single expression before a target-dependent
// cast. Only the leaf bounds need a solver query. Keep the actual IEEE terms
// for all other uses, including counterexamples.
sealed class SingleBounds(Smt smt)
{
    internal readonly record struct SingleRange(float Lo, float Hi)
    {
        public SingleRange Union(SingleRange other) => new(MathF.Min(Lo, other.Lo), MathF.Max(Hi, other.Hi));

        // Each operation rounds once to Single, just like fp.* RNE. Rounding
        // is monotone, so the extrema at the corners still enclose the result.
        public SingleRange Combine(string op, SingleRange b)
        {
            if (op == "join") return Union(b);
            if (op == "add") return new(Lo + b.Lo, Hi + b.Hi);
            if (op == "sub") return new(Lo - b.Hi, Hi - b.Lo);
            if (op != "mul") throw new System.Diagnostics.UnreachableException();
            float p = Lo * b.Lo, q = Lo * b.Hi, r = Hi * b.Lo, s = Hi * b.Hi;
            return new(MathF.Min(MathF.Min(p, q), MathF.Min(r, s)), MathF.Max(MathF.Max(p, q), MathF.Max(r, s)));
        }
    }

    readonly Dictionary<string, (string Op, Val Left, Val Right)> _operations = [];

    // A new name for a packed struct or a field read can hide the
    // comparisons on the original field. Use the source and byte offset
    // to suggest bounds only. The proof below always checks the actual
    // load, even when a copy is partial or the memory has changed.
    readonly Dictionary<string, (string Source, ulong Offset)> _sources = [];
    readonly Dictionary<(string Source, ulong Offset), SingleRange> _candidates = [];

    (string Source, ulong Offset) SourceOf(string name) => _sources.GetValueOrDefault(name, (name, 0UL));

    public void NoteSource(string target, string source, ulong offset)
    {
        var origin = SourceOf(source);
        if (offset <= ulong.MaxValue - origin.Offset)
            _sources[target] = (origin.Source, origin.Offset + offset);
    }

    // A mask below the sign bit produces [0, mask]. The difference
    // of two such Int32 values cannot wrap. Keep these bounds separate
    // from floating-point comparison literals, which need a path check.
    readonly Dictionary<string, (int Lo, int Hi)> _maskedInts = [];
    readonly Dictionary<string, SingleRange> _convertedMasks = [];

    public void TrackMask(string op, Val a, Val b, Val result)
    {
        if (op == "bvand" && (a.K ?? b.K) is ulong mask && mask <= int.MaxValue)
            _maskedInts[result.Smt] = (0, (int)mask);
        else if (op == "bvsub" && _maskedInts.TryGetValue(a.Smt, out var x) && x.Lo == 0 &&
            _maskedInts.TryGetValue(b.Smt, out var y) && y.Lo == 0)
            _maskedInts[result.Smt] = (-y.Hi, x.Hi);
    }

    public void ConvertMask(Val v, Val result)
    {
        if (_maskedInts.TryGetValue(v.Smt, out var range))
            _convertedMasks[smt.FP(result)] = new(range.Lo, range.Hi);
    }

    public void Track(Val result, string op, Val a, Val b)
    {
        if (result.Width == 32 && op is "add" or "sub" or "mul" or "join")
            _operations[smt.FP(result)] = (op, a, b);
    }

    public void SuggestEndpoint(Val v, float endpoint)
    {
        if (!float.IsFinite(endpoint) || v.K != null) return;
        SingleRange range = new(endpoint, endpoint);
        var key = SourceOf(v.Smt);
        _candidates[key] = _candidates.TryGetValue(key, out var prior) ? prior.Union(range) : range;
    }

    public SingleRange? Estimate(Val value, out Cond guard)
    {
        guard = Cond.True;
        if (value.Width != 32 || !_operations.ContainsKey(smt.FP(value))) return null;
        Dictionary<string, SingleRange> bounds = [];
        Cond inputs = Cond.True;
        string Literal(float x) => smt.FP(Smt.Const(BitConverter.SingleToUInt32Bits(x), 32));

        SingleRange? Visit(Val v, int depth)
        {
            if (depth > 64 || bounds.Count > 256) return null;
            string term = smt.FP(v);
            if (bounds.TryGetValue(term, out var range)) return range;
            if (v.K is ulong bits)
            {
                float x = BitConverter.UInt32BitsToSingle((uint)bits);
                range = new(x, x);
            }
            else if (_convertedMasks.TryGetValue(term, out range)) return range;
            else if (_operations.TryGetValue(term, out var op))
            {
                if (Visit(op.Left, depth + 1) is not { } a || Visit(op.Right, depth + 1) is not { } b) return null;
                range = a.Combine(op.Op, b);
            }
            else
            {
                if (!_candidates.TryGetValue(SourceOf(v.Smt), out range)) return null;
                inputs = smt.And(inputs, smt.Name($"(and (fp.geq {term} {Literal(range.Lo)}) (fp.leq {term} {Literal(range.Hi)}))"));
            }
            if (!float.IsFinite(range.Lo) || !float.IsFinite(range.Hi)) return null;
            bounds[term] = range;
            return range;
        }

        var result = Visit(value, 0);
        guard = inputs;
        return result;
    }

    readonly Dictionary<string, (Cond Path, int Lo, int Hi)> _casts = [];

    public void RecordCast(Val result, Cond path, SingleRange range) =>
        _casts[result.Smt] = (path, (int)range.Lo, (int)range.Hi);

    // Signed order against a constant is monotone. If both endpoints
    // agree, expose that answer only on the path that proved the bounds.
    // Adding the bounds to the path itself would make every later cast
    // query depend on the earlier floating-point arithmetic.
    public Cond Compare(string op, Val a, Val b, Cond comparison)
    {
        if (_casts.Count == 0 || op is not ("bvsge" or "bvsle" or "bvsgt" or "bvslt")) return comparison;
        bool reverse = a.K != null;
        if ((reverse ? a : b).K is not ulong k || !_casts.TryGetValue((reverse ? b : a).Smt, out var range))
            return comparison;
        bool Test(int x) => reverse ? WordOperations.Compare(op, k, unchecked((uint)x), 32)
                                    : WordOperations.Compare(op, unchecked((uint)x), k, 32);
        bool low = Test(range.Lo);
        if (low != Test(range.Hi)) return comparison;
        return low ? smt.Or(range.Path, comparison) : smt.And(smt.Not(range.Path), comparison);
    }
}

sealed partial class Proof
{
    bool TryBoundCast(Val v, Val result, Cond path)
    {
        if (_indices.Count != 0 || _predicateCasts != null || _s.SharesDefinitions ||
            _s.Singles is not { } singles || singles.Estimate(v, out var guard) is not { } range ||
            range.Lo < -2147483648f || range.Hi >= 2147483648f) return false;

        // Both ordered comparisons must hold for every symbolic input
        // on this path. In particular, they exclude NaN and infinity.
        if (Answer(_s.And(path, _s.Not(guard)), 750) != "unsat") return false;
        singles.RecordCast(result, path, range);
        return true;
    }
}
