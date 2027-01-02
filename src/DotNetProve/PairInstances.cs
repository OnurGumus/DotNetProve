using System.Text;

sealed partial class Proof
{
    sealed record PairPredicate(string Row, string Column, string Name, bool Exists);
    readonly List<PairPredicate> _pairPredicates = new();
    readonly HashSet<(string Row, string Column)> _pairIndices = new();

    // "No two elements are the same object" relates any two elements. A
    // loop needs it for the one it changes and the one it then looks at.
    bool ComparesItems => _shared.Count != 0 && _pairPredicates.Count != 0;
    const int MaxItemPoints = 8;

    // OverIndex lifts an inner quantifier to a Boolean function of the
    // outer index. For a first pass leave the function uninterpreted,
    // constraining only selected rows. Keep the real definitions intact
    // for the ordinary solver, including all counterexample checks.
    string PairDefinitions(string defs, out List<PairPredicate> lifted)
    {
        lifted = [];
        foreach (var p in _pairPredicates)
        {
            string kind = p.Exists ? "exists" : "forall";
            string body = $"({kind} (({p.Column} (_ BitVec 32))) (each_{p.Column}_{p.Row} {p.Row} {p.Column}))";
            string definition = $"(define-fun {p.Name} (({p.Row} (_ BitVec 32))) Bool {body})\n";
            // A predicate independent of the outer index is not lifted.
            if (!defs.Contains(definition, StringComparison.Ordinal)) continue;
            defs = defs.Replace(definition, $"(declare-fun {p.Name} ((_ BitVec 32)) Bool)\n");
            lifted.Add(p);
        }
        return defs;
    }

    void PairInstances(StringBuilder script, HashSet<string> names, List<PairPredicate> lifted)
    {
        var outer = _s.Quantifiers.Where(x => names.Contains(x.Name) && x.Name == $"B_{x.Q}");
        var inner = lifted.Where(p => names.Contains($"B_{p.Row}"));
        var pairs = new HashSet<(string Row, string Column)>(_pairIndices);
        var points = new HashSet<string>();

        // A false universal or true existential admits a witness. For a
        // nested predicate the column witness belongs to that specific
        // witness row, never to all rows.
        void Witness(string value, bool exists, string k, string each)
        {
            script.Append($"(declare-const {k} (_ BitVec 32))\n");
            script.Append(exists ? $"(assert (=> {value} {each}))\n" :
                $"(assert (=> (not {value}) (not {each})))\n");
            points.Add(k);
        }
        void Instance(string value, bool exists, string each) =>
            script.Append(exists ? $"(assert (=> (not {value}) (not {each})))\n" :
                $"(assert (=> {value} {each}))\n");

        foreach (var x in outer)
            Witness(x.Name, x.Exists, $"w_{x.Q}", $"(each_{x.Q} w_{x.Q})");
        foreach (var x in inner)
        {
            string r = $"w_{x.Row}", c = $"w_{x.Column}";
            Witness($"({x.Name} {r})", x.Exists, c, $"(each_{x.Column}_{x.Row} {r} {c})");
            pairs.Add((r, c));
        }
        if (ComparesItems)
        {
            var items = points.Concat(_s.ArrayIndices.TakeLast(MaxItemPoints)).Distinct().ToList();
            foreach (string r in items)
                foreach (string c in items)
                    if (r != c) pairs.Add((r, c));
        }
        // The spec may traverse the same pairs in the opposite order.
        foreach (var (r, c) in pairs.ToArray())
        {
            points.Add(r);
            points.Add(c);
            pairs.Add((c, r));
        }
        foreach (var x in outer)
            foreach (var k in points)
                Instance(x.Name, x.Exists, $"(each_{x.Q} {k})");
        foreach (var x in inner)
            foreach (var (r, c) in pairs)
                Instance($"({x.Name} {r})", x.Exists, $"(each_{x.Column}_{x.Row} {r} {c})");
    }
}
