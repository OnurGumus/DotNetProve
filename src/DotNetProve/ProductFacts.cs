using System.Text;

sealed partial class Smt
{
    // Equal operands give equal results. A first pass can often prove
    // a loop with just that fact, leaving address scaling exact.
    readonly List<(int Offset, string Operation, int Width)> _variableOperations = [];

    // Preserve the product abstraction when a predicate is rewritten as
    // a function of its index. Otherwise the same expression in the loop
    // and the predicate can receive unrelated values in the trial.
    public void LiftProduct(string rest, int offset)
    {
        const string sort = " (_ BitVec ";
        if (!rest.StartsWith(sort, StringComparison.Ordinal) || rest.Contains("(_ bv", StringComparison.Ordinal)) return;
        int end = rest.IndexOf(')');
        if (end <= sort.Length || !int.TryParse(rest.AsSpan(sort.Length, end - sort.Length), out int width) ||
            width is not (64 or 128) || !rest.AsSpan(end + 1).StartsWith(" (bvmul ", StringComparison.Ordinal)) return;
        _variableOperations.Add((offset + end + 2, "bvmul", width));
    }

    // Ground terms only. Bound the number of pairwise comparisons in the trial.
    readonly List<(string X, string Y, string Product, string Fits, int Width)> _signedProducts = [];

    public void TrackSignedProduct(Val x, Val y, Val product, Cond fits)
    {
        if (_signedProducts.Count < (x.Width == 64 ? 32 : 8) && x.K == null && y.K == null && (fits.K == null || BoundWideProducts && fits.K == true))
            _signedProducts.Add((x.Smt, y.Smt, product.Smt, fits.Smt, x.Width));
    }

    // A short chain of signed Int32 additions/subtractions changes a
    // wide total by at most 2^31 per term, on either side of a join.
    readonly HashSet<string> _signedWords = [];
    readonly Dictionary<string, (string Base, int Terms)> _adjustments = [];

    (string Base, int Terms) Adjustment(Val value) =>
        _adjustments.GetValueOrDefault(value.Smt, (value.Smt, 0));

    public bool BoundWideProducts;

    public bool HasWideProducts => _signedProducts.Any(p => p.Width == 64);

    public string? AbstractArithmetic(string definitions, bool ordered = false)
    {
        if (_variableOperations.Count == 0 || Quantifiers.Count != 0 && _signedProducts.Count == 0 &&
            _variableOperations.All(x => x.Operation == "bvmul")) return null;
        var trial = new StringBuilder();
        foreach (var (op, width) in _variableOperations.Select(x => (x.Operation, x.Width)).Distinct())
        {
            string sort = $"(_ BitVec {width})";
            trial.Append($"(declare-fun trial_{op}{width} ({sort} {sort}) {sort})\n");
        }
        // Replace only operators recorded while emitting this exact batch.
        // Never substitute by name inside an unrelated or nested expression.
        int from = 0;
        foreach (var (at, operation, width) in _variableOperations)
        {
            string op = $"({operation} ";
            if (!definitions.AsSpan(at).StartsWith(op, StringComparison.Ordinal)) return null;
            trial.Append(definitions, from, at - from).Append($"(trial_{operation}{width} ");
            from = at + op.Length;
        }
        trial.Append(definitions, from, definitions.Length - from);
        if (_signedProducts.Count != 0) AppendProductBounds(trial, ordered);
        return trial.ToString();
    }

    void AppendProductBounds(StringBuilder trial, bool ordered)
    {
        // For nonnegative Int32 factors, a combined bit length of at most
        // 31 guarantees a representable product. Unsigned bounds below
        // 2^31 exclude negative inputs. Only order products that fit.
        trial.Append("(define-fun smallProduct ((x (_ BitVec 32)) (y (_ BitVec 32))) Bool (or");
        for (int bits = 1; bits <= 30; bits++)
            trial.Append($" (and (bvult x (_ bv{1u << bits} 32)) (bvult y (_ bv{1u << (31 - bits)} 32)))");
        trial.Append("))\n");
        foreach (var a in _signedProducts)
        {
            if (a.Width == 64)
            {
                // Two sign-extended Int32 factors have magnitude at most
                // 2^31. Their exact product always fits in a signed Int64.
                string Widened(string v) => $"(= {v} ((_ sign_extend 32) ((_ extract 31 0) {v})))";
                trial.Append($"(assert (=> (and {Widened(a.X)} {Widened(a.Y)}) {a.Fits}))\n");
            }
            else trial.Append($"(assert (=> (smallProduct {a.X} {a.Y}) {a.Fits}))\n");
            // Bound products of nonnegative factors by their combined
            // bit lengths. This also covers a running total wider than
            // Int32 multiplied by a smaller weight.
            if (a.Width == 64 && BoundWideProducts)
            {
                string Below(string value, int bits) => $"(bvult {value} (_ bv{1UL << bits} 64))";
                for (int bits = 8; bits <= 28; bits += 4)
                {
                    trial.Append($"(assert (=> (and {Below(a.X, bits)} {Below(a.Y, bits)}) {Below(a.Product, 2 * bits)}))\n");
                    // The total may also be negative after a removal.
                    // -2^(63-bits) <= x < 2^(63-bits) and 0 <= y < 2^bits.
                    string Signed(string x, int b) => $"(= {x} ((_ sign_extend {b}) ((_ extract {63 - b} 0) {x})))";
                    trial.Append($"(assert (=> (and {Signed(a.X, bits)} {Below(a.Y, bits)}) {a.Fits}))\n");
                    // One extra sign bit leaves at least 2^34 of slack
                    // for all buckets here, more than four Int32 changes.
                    if (_adjustments.TryGetValue(a.X, out var delta) && delta.Terms <= 4)
                        trial.Append($"(assert (=> (and {Signed(delta.Base, bits + 1)} {Below(a.Y, bits)}) {a.Fits}))\n");
                }
            }
            // For sorted observations compare the first product with
            // each subsequent one. A common nonnegative factor preserves
            // signed order, including when the other operand is negative.
            if (ordered && a.Width == 64 && _signedProducts[0] is { Width: 64 } probe && a != probe)
            {
                string guard = $"(and {a.Fits} {probe.Fits} (= {a.Y} {probe.Y}) (bvsge {a.Y} (_ bv0 64)))";
                trial.Append($"(assert (=> (and {guard} (bvsle {a.X} {probe.X})) (bvsle {a.Product} {probe.Product})))\n");
                trial.Append($"(assert (=> (and {guard} (bvsle {probe.X} {a.X})) (bvsle {probe.Product} {a.Product})))\n");
            }
            // Keep the linear fit facts for larger batches. Pairwise
            // monotonicity would dominate every check in a nested loop.
            if (_signedProducts.Count > 8 && !BoundWideProducts) continue;
            string zero = $"(_ bv0 {a.Width})";
            trial.Append($"(assert (=> (and {a.Fits} (bvsge {a.X} {zero}) (bvsge {a.Y} {zero})) " +
                $"(bvsge {a.Product} {zero})))\n");
            foreach (var b in _signedProducts)
            {
                if (a == b || a.Width != b.Width ||
                    _signedProducts.Count > 8 && (a.Fits == "true" || b.Fits == "true")) continue;
                trial.Append($"(assert (=> (and {a.Fits} {b.Fits} (bvsge {a.X} {zero}) (bvsge {a.Y} {zero}) " +
                    $"(bvsle {a.X} {b.X}) (bvsle {a.Y} {b.Y})) (bvsle {a.Product} {b.Product})))\n");
            }
        }
    }
}
