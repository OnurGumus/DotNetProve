using System.Text.RegularExpressions;

// Bit-blasting a product costs thousands of gates, even when a claim only needs
// equal factors to give equal products. Ask that weaker question first.
static partial class ProductQuery
{
    // Z3's own work count: well under a second on a fast machine.
    public const int Work = 2_000_000;
    public const string Check = "(check-sat-using (then simplify propagate-values solve-eqs smt))";

    [GeneratedRegex(@"^(\(define-fun \S+ \(\) \(_ BitVec (\d+)\) \()bvmul (.+)$", RegexOptions.Multiline | RegexOptions.CultureInvariant)]
    private static partial Regex Product();

    [GeneratedRegex(@"\(_ bv(\d+) \d+\)", RegexOptions.CultureInvariant)]
    private static partial Regex Constant();

    // An element's offset, an index times its size, is a shift: cheap to
    // bit-blast, and an unknown function would only lose its meaning.
    static bool Shift(string factors) => Constant().Matches(factors).Any(m =>
        System.Numerics.BigInteger.Parse(m.Groups[1].Value, System.Globalization.CultureInfo.InvariantCulture).IsPowerOfTwo);

    public static bool Applies(string defs) => Product().Matches(defs).Any(m => !Shift(m.Groups[3].Value));

    // Each product becomes an unknown function of its two factors in a fixed
    // order. Multiplication is one such function, so unsat carries over. Any
    // other answer says nothing about the real question.
    public static string Abstract(string defs)
    {
        var widths = new SortedSet<int>();
        string body = Product().Replace(defs, m =>
        {
            if (Shift(m.Groups[3].Value)) return m.Value;
            widths.Add(int.Parse(m.Groups[2].Value, System.Globalization.CultureInfo.InvariantCulture));
            return $"{m.Groups[1].Value}product_{m.Groups[2].Value} {m.Groups[3].Value}";
        });
        return string.Concat(widths.Select(w =>
            $"(declare-fun product_of_{w} ((_ BitVec {w}) (_ BitVec {w})) (_ BitVec {w}))\n" +
            $"(define-fun product_{w} ((a (_ BitVec {w})) (b (_ BitVec {w}))) (_ BitVec {w})\n" +
            $"  (ite (bvule a b) (product_of_{w} a b) (product_of_{w} b a)))\n")) + body;
    }
}
