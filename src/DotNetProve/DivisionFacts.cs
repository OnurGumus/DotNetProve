using System.Numerics;

sealed partial class Smt
{
    // A wide division by a constant is a circuit Z3 can't compare with
    // another one: x / 600000000 < y / 600000000 times out at 64 bits.
    // State facts for each pair of values divided by the same positive
    // constant k. They hold for every x and y, whatever the path:
    //   x <= y  implies  x / k <= y / k  (and x = y implies equal quotients)
    // Once a remainder by k is taken too, relate it to the quotient:
    //   x / k < y / k  exactly when  x - x % k < y - y % k  (and so for =)
    // Here x - x % k is x / k * k without a multiplication, so it can't wrap.
    const int MaxDivisionPartners = 8;

    sealed class DivisionsBy
    {
        public readonly List<(string Of, string Quotient, string Multiple)> Values = [];
        public bool Remainder;
    }

    readonly Dictionary<(bool Signed, int Width, ulong By), DivisionsBy> _divisions = new();

    // A quantifier's body is re-read as a function of its index, where a
    // fact about one value can't be stated.
    public bool StateDivisionFacts = true;

    void RelateDivision(string op, Val x, Val by)
    {
        bool signed = op is "bvsdiv" or "bvsrem";
        if (!StateDivisionFacts || !signed && op is not ("bvudiv" or "bvurem")) return;
        int w = x.Width;
        // A power of two only moves bits. A negative divisor turns the order round.
        if (w is not (32 or 64) || x.K != null || by.K is not ulong k || k < 2 || BitOperations.IsPow2(k) ||
            signed && k >> (w - 1) != 0) return;
        if (!_divisions.TryGetValue((signed, w, k), out var known)) _divisions[(signed, w, k)] = known = new();
        string kind = signed ? "bvs" : "bvu";
        var values = known.Values;
        if (op is "bvsrem" or "bvurem" && !known.Remainder)
        {
            known.Remainder = true;
            for (int i = 1; i < values.Count; i++)
                for (int j = 0; j < i; j++)
                    RelateMultiples(kind, values[i], values[j]);
        }
        if (values.Count == MaxDivisionPartners || values.Any(v => v.Of == x.Smt)) return;
        string sort = $"(_ BitVec {w})";
        var added = (Of: x.Smt, Quotient: Define("t", sort, "()", $"({kind}div {x.Smt} {by.Smt})"),
            Multiple: Define("t", sort, "()", $"(bvsub {x.Smt} ({kind}rem {x.Smt} {by.Smt}))"));
        foreach (var v in values)
        {
            Defs.Append($"(assert (=> (= {added.Of} {v.Of}) (= {added.Quotient} {v.Quotient})))\n")
                .Append($"(assert (=> ({kind}le {added.Of} {v.Of}) ({kind}le {added.Quotient} {v.Quotient})))\n")
                .Append($"(assert (=> ({kind}le {v.Of} {added.Of}) ({kind}le {v.Quotient} {added.Quotient})))\n");
            if (known.Remainder) RelateMultiples(kind, added, v);
        }
        values.Add(added);
    }

    void RelateMultiples(string kind, (string Of, string Quotient, string Multiple) x, (string Of, string Quotient, string Multiple) y) =>
        Defs.Append($"(assert (= ({kind}lt {x.Quotient} {y.Quotient}) ({kind}lt {x.Multiple} {y.Multiple})))\n")
            .Append($"(assert (= (= {x.Quotient} {y.Quotient}) (= {x.Multiple} {y.Multiple})))\n");
}
