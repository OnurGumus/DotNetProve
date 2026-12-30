using System.Numerics;
using System.Text;

sealed partial class Smt
{
    // Comparing two 64-bit divisions by 600000000 can time out in Z3.
    // For positive k both x / k and x - x % k are nondecreasing in x.
    // The latter is (x / k) * k, which cannot wrap even for negative x.
    const int MaxDivisionPartners = 8;

    sealed class DivisionsBy
    {
        public readonly List<(string Of, string Result)> Quotients = [];
        public readonly List<(string Of, string Result)> Multiples = [];
        public readonly List<(string Of, string Result)> Remainders = [];
    }

    readonly Dictionary<(bool Signed, int Width, ulong By), DivisionsBy> _divisions = new();
    readonly Dictionary<string, (string Of, string Kind, DivisionsBy Group)> _remainders = new();

    // A quantifier's body is re-read as a function of its index, where a
    // fact about one value can't be stated.
    public bool StateDivisionFacts = true;

    readonly List<(Val Dividend, Val Divisor, Val Quotient)> _variableDivisions = [];

    readonly StringBuilder _positiveDivisionFacts = new();

    public IEnumerable<ulong> WideDivisors => _divisions
        .Where(pair => pair.Key.Width == 64 && pair.Value.Quotients.Count != 0)
        .Select(pair => pair.Key.By).Distinct();

    public bool HasVariableDivisions => _variableDivisions.Count > 0;

    // Lifted predicate definitions and scalar reads must use the same
    // function. Relax only definitions returning a signed Int32 quotient.
    // Exact division is an interpretation of candidate, including at zero.
    // Keep halving exact so a binary search can still shrink its interval.
    public string AbstractDivisions(string definitions) =>
        """
        (declare-fun candidate ((_ BitVec 32) (_ BitVec 32)) (_ BitVec 32))
        (define-fun trialDiv ((x (_ BitVec 32)) (y (_ BitVec 32))) (_ BitVec 32)
          (ite (= y #x00000002) (bvsdiv x #x00000002)
            (ite (and (bvsge x #x00000000) (bvsgt y #x00000000) (bvugt (candidate x y) x))
              x (candidate x y))))

        """ + definitions.Replace("(_ BitVec 32) (bvsdiv ", "(_ BitVec 32) (trialDiv ", StringComparison.Ordinal) +
        _positiveDivisionFacts;

    // For a fixed nonnegative dividend, increasing a positive divisor
    // can only decrease the truncated quotient. Guard both divisors,
    // since signed division reverses this order for negative dividends.
    void PositiveDivisions(Val x, Val by, Val result)
    {
        if (_variableDivisions.Count >= MaxDivisionPartners) return;
        string zero = $"(_ bv0 {x.Width})";
        string valid = $"(and (bvsge {x.Smt} {zero}) (bvsgt {by.Smt} {zero}))";
        _positiveDivisionFacts.Append($"(assert (=> {valid} (and (bvsge {result.Smt} {zero}) (bvsle {result.Smt} {x.Smt}))))\n");
        foreach (var (other, divisor, quotient) in _variableDivisions)
        {
            string both = $"(and {valid} (= {x.Smt} {other.Smt}) (bvsgt {divisor.Smt} {zero}))";
            _positiveDivisionFacts.Append($"(assert (=> (and {both} (bvsle {by.Smt} {divisor.Smt})) (bvsge {result.Smt} {quotient.Smt})))\n")
                .Append($"(assert (=> (and {both} (bvsge {by.Smt} {divisor.Smt})) (bvsle {result.Smt} {quotient.Smt})))\n");
        }
        _variableDivisions.Add((x, by, result));
    }

    void RelateDivision(string op, Val x, Val by, Val result)
    {
        if (!StateDivisionFacts) return;
        if (op == "bvsub")
        {
            // Two reads of the same ticks can have different names. State
            // the order only for the actual dividend minus its remainder.
            // Z3 can then match equal reads without assuming x is that dividend.
            if (_remainders.Count != 0 && _remainders.TryGetValue(by.Smt, out var rem))
            {
                string multiple = rem.Of == x.Smt ? result.Smt : $"(bvsub {rem.Of} {by.Smt})";
                RelateOrder(rem.Kind, rem.Group.Multiples, rem.Of, multiple);
            }
            return;
        }
        bool signed = op is "bvsdiv" or "bvsrem";
        if (!signed && op is not ("bvudiv" or "bvurem")) return;
        int w = x.Width;
        if (op == "bvsdiv" && w == 32 && by.K == null)
            PositiveDivisions(x, by, result);
        // A power of two only moves bits. A negative divisor turns the order round.
        if (w is not (32 or 64) || x.K != null || by.K is not ulong k || k < 2 || BitOperations.IsPow2(k) ||
            signed && k >> (w - 1) != 0) return;
        if (!_divisions.TryGetValue((signed, w, k), out var known)) _divisions[(signed, w, k)] = known = new();
        string kind = signed ? "bvs" : "bvu";
        // A cast of nonnegative ticks to ulong can mix unsigned division
        // with signed remainder. Both interpretations of k must be positive.
        string otherKind = signed ? "bvu" : "bvs";
        var other = k >> (w - 1) == 0 ? _divisions.GetValueOrDefault((!signed, w, k)) : null;
        var values = known.Quotients;
        if (op is "bvsrem" or "bvurem")
        {
            if (known.Remainders.Count == MaxDivisionPartners || !_remainders.TryAdd(result.Smt, (x.Smt, kind, known))) return;
            known.Remainders.Add((x.Smt, result.Smt));
            foreach (var (dividend, quotient) in values)
                if (dividend == x.Smt) Reconstruct(quotient, result.Smt);
            if (known.Remainders.Count == 1)
            {
                RelatePairs(values, kind, kind, 1);
                if (other != null) RelatePairs(other.Quotients, otherKind, kind, 1);
            }
            return;
        }
        if (!RelateOrder(kind, values, x.Smt, result.Smt)) return;
        foreach (var (dividend, remainder) in known.Remainders)
            if (dividend == x.Smt) Reconstruct(result.Smt, remainder);
        if (known.Remainders.Count > 0) RelatePairs(values, kind, kind, values.Count - 1);
        if (other?.Remainders.Count > 0) RelatePairs(values, kind, otherKind, values.Count - 1);

        // Only match the same dividend, divisor, width and signedness.
        // The quotient truncates toward zero, even at the signed minimum.
        void Reconstruct(string quotient, string rem) =>
            Defs.Append($"(assert (= (bvadd (bvmul {quotient} {by.Smt}) {rem}) {x.Smt}))\n");

        // On the first remainder, visit all existing pairs. On each new
        // division, visit just the pairs containing the new quotient.
        void RelatePairs(List<(string Of, string Result)> terms, string div, string rem, int start)
        {
            string Multiple(string t) => $"(bvsub {t} ({rem}rem {t} {by.Smt}))";
            for (int i = start; i < terms.Count; i++)
                for (int j = 0; j < i; j++)
                {
                    var (a, q) = terms[j];
                    var (b, r) = terms[i];
                    string m = Multiple(a), n = Multiple(b);
                    string facts = $"(and (= ({div}lt {q} {r}) ({rem}lt {m} {n})) (= (= {q} {r}) (= {m} {n})))";
                    if (div != rem)
                        facts = $"(=> (and (bvsge {a} (_ bv0 {w})) (bvsge {b} (_ bv0 {w}))) {facts})";
                    Defs.Append($"(assert {facts})\n");
                }
        }
    }

    bool RelateOrder(string kind, List<(string Of, string Result)> values, string x, string result)
    {
        if (values.Count == MaxDivisionPartners || values.Any(v => v.Of == x)) return false;
        foreach (var v in values)
        {
            Defs.Append($"(assert (=> (= {x} {v.Of}) (= {result} {v.Result})))\n")
                .Append($"(assert (=> ({kind}le {v.Of} {x}) ({kind}le {v.Result} {result})))\n")
                .Append($"(assert (=> ({kind}le {x} {v.Of}) ({kind}le {result} {v.Result})))\n");
        }
        values.Add((x, result));
        return true;
    }
}
