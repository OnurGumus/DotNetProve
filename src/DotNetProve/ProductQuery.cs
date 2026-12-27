using System.Text;

// Equal operands give equal results without expanding a fingerprint into
// gates. Allow any function for xor and any commutative product that
// vanishes on a zero factor. This includes loops with empty dimensions.
// The real operators are one interpretation, so only unsat carries over.
sealed class ProductQuery
{
    public int Work => _products == 2 ? 5_000_000 : 2_000_000;
    public const int CoarseWork = 32_000_000;
    // Fall back to smt if bit-blasting reaches its resource limit mid-tactic.
    public const string CoarseCheck = "(check-sat-using (then simplify propagate-values solve-eqs (or-else (then ackermannize_bv bit-blast sat) smt)))";
    public const string Check = "(check-sat-using (then simplify propagate-values solve-eqs smt))";

    // Defs is append-only. Register each binary operator at emission, never
    // when reusing a shared definition. Xor by itself needs no extra query.
    public readonly record struct Binary(string Op, int Width, string Left, string Right, bool Constant);
    readonly List<(int Offset, string Name, Binary Term)> _operators = new();
    int _products;
    public bool HasOrder { get; private set; }
    static bool Order(string op) => op is "bvslt" or "bvsle" or "bvsgt" or "bvsge";
    public bool HasProducts => _products > 0;
    // Strides and constant multipliers usually need exact arithmetic.
    public bool TryCoarse => _products >= 2 && !_operators.Any(p => p.Term is { Op: "bvmul", Constant: true });

    public void Record(int offset, string name, Binary term)
    {
        _operators.Add((offset, name, term));
        if (term.Op == "bvmul") _products++;
        HasOrder |= Order(term.Op);
    }

    // List storage slices words into bytes. Give each arithmetic result
    // its own symbol so simplify can reassemble the bytes before solve-eqs
    // substitutes the original expression. These equalities are exact.
    public string Materialize(string defs)
    {
        var result = new StringBuilder(defs.Length);
        int start = 0;
        foreach (var (offset, name, term) in _operators)
        {
            if (term.Op is not ("bvmul" or "bvadd" or "bvsub")) continue;
            string sort = $"(_ BitVec {term.Width})";
            string prefix = $"(define-fun {name} () {sort} (";
            int pos = offset - prefix.Length;
            if (pos < start || !defs.AsSpan(pos).StartsWith(prefix, StringComparison.Ordinal)) return defs;
            int end = defs.IndexOf('\n', offset);
            if (end < 0) return defs;
            result.Append(defs, start, pos - start);
            result.Append($"(declare-const {name} {sort})\n(assert (= {name} (");
            result.Append(defs, offset, end - offset).Append(")\n");
            start = end + 1;
        }
        return result.Append(defs, start, defs.Length - start).ToString();
    }

    public string Abstract(string defs, bool coarse = false)
    {
        var ops = _operators.Where(p => coarse || p.Term.Op is "bvmul" or "bvxor");
        var result = new StringBuilder(defs.Length);
        var orders = new HashSet<int>();
        foreach (var (op, w) in ops.Select(p => (p.Term.Op, p.Term.Width)).Distinct().Order())
        {
            if (Order(op))
            {
                // x >= y is !(x < y), x > y is y < x. The true signed
                // order is one interpretation of this arbitrary relation.
                if (orders.Add(w))
                    result.Append($"(declare-fun less_{w} ((_ BitVec {w}) (_ BitVec {w})) Bool)\n");
                string args = op is "bvsgt" or "bvsle" ? "b a" : "a b";
                string test = $"(less_{w} {args})";
                if (op is "bvsge" or "bvsle") test = $"(not {test})";
                result.Append($"(define-fun {op}_of_{w} ((a (_ BitVec {w})) (b (_ BitVec {w}))) Bool {test})\n");
                continue;
            }
            result.Append($"(declare-fun {op}_of_{w} ((_ BitVec {w}) (_ BitVec {w})) (_ BitVec {w}))\n");
            if (op == "bvmul")
            {
                result.Append($"(define-fun product_{w} ((a (_ BitVec {w})) (b (_ BitVec {w}))) (_ BitVec {w})\n");
                result.Append($"  (ite (or (= a (_ bv0 {w})) (= b (_ bv0 {w}))) (_ bv0 {w})\n");
                result.Append($"    (ite (bvule a b) (bvmul_of_{w} a b) (bvmul_of_{w} b a))))\n");
            }
        }
        int start = 0;
        foreach (var (offset, _, term) in ops)
        {
            var (op, width, _, _, _) = term;
            result.Append(defs, start, offset - start);
            result.Append(op == "bvmul" ? "product_" : op + "_of_").Append(width);
            start = offset + op.Length;
        }
        result.Append(defs, start, defs.Length - start);
        if (!coarse && _products == 2)
        {
            var pair = ops.Where(p => p.Term.Op == "bvmul").ToArray();
            var (_, a, x) = pair[0];
            var (_, b, y) = pair[1];
            if (x.Width == y.Width && x.Width is 32 or 64)
            {
                Bound(a, x, b, y);
                Bound(b, y, a, x);
            }
        }
        return result.ToString();

        // Unsigned comparisons bound all four factors by 2^(w/2-1)-1.
        // Then neither product can wrap or set its sign bit. Outside that
        // range, signed multiplication need not preserve order.
        void Bound(string a, Binary x, string b, Binary y)
        {
            int w = x.Width;
            string limit = $"(_ bv{(1UL << (w / 2 - 1)) - 1} {w})";
            result.Append($"(assert (=> (and (bvule {x.Left} {y.Left}) (bvule {x.Right} {y.Right}) ");
            result.Append($"(bvule {y.Left} {limit}) (bvule {y.Right} {limit})) ");
            result.Append($"(and (bvsge {a} (_ bv0 {w})) (bvsle {a} {b}))))\n");
        }
    }
}
