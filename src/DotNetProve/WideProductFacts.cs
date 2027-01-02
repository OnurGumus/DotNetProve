using System.Text;

sealed partial class Smt
{
    // Undoing a product and reducing factors before multiplying are both
    // facts about integers. Z3 can spend its whole budget rediscovering
    // them from the circuits. State them only for products that can't wrap.
    const int MaxExactProducts = 16;

    // A value known to fit in Bits. Signed values lie in [-2^(Bits-1), 2^(Bits-1)),
    // the others in [0, 2^Bits).
    readonly record struct WordRange(int Bits, bool Signed)
    {
        public int SignedBits => Signed ? Bits : Bits + 1;
    }

    readonly record struct Reduction(string Of, string By, WordRange Range, bool Signed);

    readonly Dictionary<string, WordRange> _ranges = [];
    readonly Dictionary<string, Reduction> _reductions = [];
    readonly Dictionary<string, (Val X, Val Y)> _exactProducts = [];

    // Only the exact arithmetic pass reads these. Their products and
    // remainders would add circuits to every bit-blasted query.
    readonly StringBuilder _wideProductFacts = new();

    public bool HasVariableOperations => _variableOperations.Count > 0;

    public string WithProductFacts(string definitions) =>
        _wideProductFacts.Length == 0 ? definitions : definitions + _wideProductFacts;

    WordRange? RangeOf(Val v) =>
        v.K is ulong k ? new(64 - System.Numerics.BitOperations.LeadingZeroCount(k), false)
        : _ranges.TryGetValue(v.Smt, out var range) ? range : null;

    static string Extended(string value, int bits, bool signed) =>
        bits == 0 ? value : $"((_ {(signed ? "sign" : "zero")}_extend {bits}) {value})";

    void TrackExtension(Val v, Val result, bool signed)
    {
        if (!StateDivisionFacts) return;
        // A nonnegative value keeps its range under either extension as
        // long as the narrow word's sign bit is clear.
        var range = RangeOf(v) is { Signed: false } known && known.Bits < v.Width ? known : new(v.Width, signed);
        _ranges[result.Smt] = range;
        int bits = result.Width - v.Width;
        if (_reductions.TryGetValue(v.Smt, out var r) && r.Signed == signed)
            _reductions[result.Smt] = new(Extended(r.Of, bits, signed), Extended(r.By, bits, signed), r.Range, signed);
    }

    static bool Fits(WordRange x, WordRange y, int width, bool signed) =>
        signed ? x.SignedBits + y.SignedBits <= width : !x.Signed && !y.Signed && x.Bits + y.Bits <= width;

    void RelateProduct(string op, Val x, Val y, Val result)
    {
        if (!StateDivisionFacts) return;
        if (op == "bvmul")
        {
            if (RangeOf(x) is { } a && RangeOf(y) is { } b && _exactProducts.Count < MaxExactProducts &&
                (Fits(a, b, x.Width, true) || Fits(a, b, x.Width, false)))
                _exactProducts[result.Smt] = (x, y);
            return;
        }
        bool signed = op is "bvsdiv" or "bvsrem";
        bool remainder = op is "bvsrem" or "bvurem";
        if (!signed && !remainder && op != "bvudiv") return;
        int w = x.Width;
        if (remainder)
        {
            // The remainder keeps the dividend's sign and is no larger.
            var full = new WordRange(w, signed);
            var of = RangeOf(x) ?? full;
            if (signed || !of.Signed)
            {
                if (of.Bits < w) _ranges[result.Smt] = of;
                _reductions[result.Smt] = new(x.Smt, y.Smt, of, signed);
            }
        }
        if (!_exactProducts.TryGetValue(x.Smt, out var product) ||
            RangeOf(product.X) is not { } left || RangeOf(product.Y) is not { } right ||
            !Fits(left, right, w, signed)) return;
        string nonzero = $"(not (= {y.Smt} (_ bv0 {w})))";
        // (p * q) / q is p and (p * q) % q is 0, for either factor.
        void Undo(Val factor, Val other) => _wideProductFacts.Append(
            $"(assert (=> (and {nonzero} (= {y.Smt} {factor.Smt})) (= {result.Smt} {(remainder ? $"(_ bv0 {w})" : other.Smt)})))\n");
        Undo(product.Y, product.X);
        Undo(product.X, product.Y);
        if (!remainder) return;
        // (p % m) * q and p * q leave the same remainder by m. Truncation
        // keeps the sign of p, so this holds for negative factors as well.
        // Reduce both products to the factors before any earlier remainder.
        var (p, leftRange) = Unreduced(product.X, left);
        var (q, rightRange) = Unreduced(product.Y, right);
        if ((p != product.X.Smt || q != product.Y.Smt) && Fits(leftRange, rightRange, w, signed))
            _wideProductFacts.Append($"(assert (=> {nonzero} (= {result.Smt} ({op} (bvmul {p} {q}) {y.Smt}))))\n");

        (string Value, WordRange Range) Unreduced(Val factor, WordRange range)
        {
            if (!_reductions.TryGetValue(factor.Smt, out var r) || r.Signed != signed) return (factor.Smt, range);
            // Either branch can be selected, so the wider range must fit.
            var wider = r.Range.SignedBits >= range.SignedBits ? r.Range : range;
            return ($"(ite (= {y.Smt} {r.By}) {r.Of} {factor.Smt})", wider);
        }
    }
}
