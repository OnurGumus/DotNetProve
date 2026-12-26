using System.Text;

sealed partial class Proof
{
    // Track only signed integer -> Double conversions and the two rounded
    // operations themselves. Propagating a shape through a cast, a store
    // with a different width or a phi node could silently lose a rounding.
    readonly Dictionary<string, Val> _ratioIntegers = new();
    readonly Dictionary<string, (Val X, Val Y)> _ratios = new();
    readonly Dictionary<string, (Val Arg, int Scale, bool Multiply)> _scaled = new();
    readonly List<RatioTest> _ratioTests = new();
    sealed record RatioTest(Val X, Val Y, Val Limit, int Scale, bool ScaledLeft,
        string Name, string Expression, string LessOrEqual);

    // Compare (x / y, ...) keys by cross multiplication only when both
    // divisions are exact. A signed 32-bit integer converts exactly to
    // Double. Dividing by 2^k for 0 <= k <= 31 changes only the exponent
    // of a nonzero input, and both cross products fit in signed 64 bits.
    int _ratioChecks;
    (Val Left, Val Right)? ExactRatioKeys(Val left, Val right, Cond path)
    {
        if (_indices.Count != 0 || _ratioChecks >= 8 ||
            !_ratios.TryGetValue(left.Smt, out var a) || !_ratios.TryGetValue(right.Smt, out var b))
            return null;

        Val Wide(Val v) => _s.Resize(v, 64, true);
        Cond Exact(Val x, Val y)
        {
            Val zero = Smt.Const(0, 64);
            Cond fits = _s.Compare("=", x, Wide(_s.Resize(x, 32, true)));
            Cond power = _s.Compare("=", _s.Binary("bvand", y, _s.Binary("bvsub", y, Smt.Const(1, 64))), zero);
            Cond bounded = _s.And(_s.Compare("bvsgt", y, zero), _s.Compare("bvsle", y, Smt.Const(1UL << 31, 64)));
            return _s.And(fits, _s.And(power, bounded));
        }

        Val ax = Wide(a.X), ay = Wide(a.Y), bx = Wide(b.X), by = Wide(b.Y);
        Cond guard = _s.And(Exact(ax, ay), Exact(bx, by));
        // The proof is local to this comparison. Never assume the guard
        // on another path, or use the rewrite on an inconclusive answer.
        _ratioChecks++;
        if (Answer(_s.And(path, _s.Not(guard)), limitMs: 500) != "unsat") return null;
        return (_s.Binary("bvmul", ax, by), _s.Binary("bvmul", bx, ay));
    }

    void RatioOperation(string op, Val left, Val right, Val result)
    {
        if (result.Width != 64 || _indices.Count != 0) return;
        if (op == "div" && _ratioIntegers.TryGetValue(left.Smt, out var x)
            && _ratioIntegers.TryGetValue(right.Smt, out var y))
            _ratios[result.Smt] = (x, y);
        if (op is not ("div" or "mul") || right.K is not ulong bits || right.Width != 64) return;
        double scale = BitConverter.UInt64BitsToDouble(bits);
        if (scale is >= 1 and <= 1024 && scale == Math.Truncate(scale))
            _scaled[result.Smt] = (left, (int)scale, op == "mul");
    }

    void RatioComparison(string kind, Val a, Val b, string name, string expression)
    {
        if (_indices.Count != 0 || _ratioTests.Count >= 8 || kind is not ("leq" or "gt")) return;
        bool left = _scaled.TryGetValue(a.Smt, out var scale) && scale.Multiply;
        if (!left && (!_scaled.TryGetValue(b.Smt, out scale) || scale.Multiply)) return;
        if (!_ratios.TryGetValue((left ? scale.Arg : a).Smt, out var ratio) ||
            !_ratioIntegers.TryGetValue((left ? b : scale.Arg).Smt, out var limit)) return;
        // The complement of gt is leq only under the positive divisor guard.
        _ratioTests.Add(new(ratio.X, ratio.Y, limit, scale.Scale, left, name, expression,
            kind == "leq" ? name : $"(not {name})"));
    }

    // Each comparison is replaced by a free Boolean. Constrain only those
    // pairs for which the original operations imply the relation below.
    // A model of this weaker query must never become a counterexample.
    string? RatioQuery(string defs)
    {
        if (_ratioTests.Count < 2) return null;
        var facts = new StringBuilder();
        var ranges = new Dictionary<int, string[]>();
        for (int i = 0; i < _ratioTests.Count; i++)
        for (int j = 0; j < i; j++)
        {
            var a = _ratioTests[i];
            var b = _ratioTests[j];
            if (a.Scale != b.Scale || a.Y.Smt != b.Y.Smt || a.Limit.Smt != b.Limit.Smt
                || a.X.Width != b.X.Width) continue;
            string y = a.Y.Smt;
            int w = a.Y.Width;
            string guard = $"(bvsgt {y} (_ bv0 {w}))";
            if (a.ScaledLeft != b.ScaledLeft)
            {
                if (!ranges.TryGetValue(a.Scale, out var excluded))
                    ranges[a.Scale] = excluded = ExcludedThresholds(a.Scale);
                string t = a.Limit.Smt;
                int bits = a.Limit.Width;
                guard += $" (bvule {y} (_ bv{MaxDivisor(a.Scale)} {w})) (bvule {t} (_ bv{a.Scale} {bits}))";
                foreach (string k in excluded) guard += $" (not (= {t} (_ bv{k} {bits})))";
            }
            // With a positive denominator and scale, conversion, division
            // and multiplication are all nondecreasing in the numerator.
            Order(a, b);
            Order(b, a);
            void Order(RatioTest low, RatioTest high) =>
                facts.Append($"(assert (=> (and {guard} (bvsle {low.X.Smt} {high.X.Smt}) {high.LessOrEqual}) {low.LessOrEqual}))\n");
        }
        if (facts.Length == 0) return null;
        foreach (var test in _ratioTests)
            defs = defs.Replace($"(define-fun {test.Name} () Bool {test.Expression})\n",
                $"(declare-const {test.Name} Bool)\n", StringComparison.Ordinal);
        return defs + facts;
    }

    // Bound the cost per scale. Verify the *actual* binary64 comparisons
    // immediately on either side of the candidate last accepted integer.
    // Both tests are monotone, so if both accept q and reject q+1 their
    // answers agree for every signed numerator. A round trip like
    // (55.0 / 100.0) * 100.0 > 55.0 must exclude that threshold.
    static int MaxDivisor(int scale) => (1 << 20) / scale;

    static string[] ExcludedThresholds(int scale)
    {
        var excluded = new List<string>();
        for (int t = 0; t <= scale; t++)
        {
            double fraction = (double)t / scale;
            for (int y = 1; y <= MaxDivisor(scale); y++)
            {
                int q = t * y / scale;
                double a = (double)q / y, b = (double)(q + 1) / y;
                if (a <= fraction && b > fraction && a * scale <= t && b * scale > t) continue;
                excluded.Add(t.ToString(System.Globalization.CultureInfo.InvariantCulture));
                break;
            }
        }
        return excluded.ToArray();
    }
}
