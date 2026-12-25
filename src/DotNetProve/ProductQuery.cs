using System.Text;

// Equal operands give equal results without expanding a fingerprint into
// gates. Allow any function for xor and any commutative one for products.
// The real operators are one interpretation, so only unsat carries over.
sealed class ProductQuery
{
    public const int Work = 2_000_000;
    public const string Check = "(check-sat-using (then simplify propagate-values solve-eqs smt))";

    // Defs is append-only. Register each binary operator at emission, never
    // when reusing a shared definition. Xor by itself needs no extra query.
    readonly List<(int Offset, string Op, int Width)> _operators = new();
    public bool HasProducts { get; private set; }

    public void Record(int offset, string op, int width)
    {
        _operators.Add((offset, op, width));
        HasProducts |= op == "bvmul";
    }

    public string Abstract(string defs)
    {
        var result = new StringBuilder(defs.Length);
        foreach (var (op, w) in _operators.Select(p => (p.Op, p.Width)).Distinct().Order())
        {
            result.Append($"(declare-fun {op}_of_{w} ((_ BitVec {w}) (_ BitVec {w})) (_ BitVec {w}))\n");
            if (op == "bvmul")
            {
                result.Append($"(define-fun product_{w} ((a (_ BitVec {w})) (b (_ BitVec {w}))) (_ BitVec {w})\n");
                result.Append($"  (ite (bvule a b) (bvmul_of_{w} a b) (bvmul_of_{w} b a)))\n");
            }
        }
        int start = 0;
        foreach (var (offset, op, width) in _operators)
        {
            result.Append(defs, start, offset - start);
            result.Append(op == "bvmul" ? "product_" : "bvxor_of_").Append(width);
            start = offset + op.Length;
        }
        return result.Append(defs, start, defs.Length - start).ToString();
    }
}
