using System.Numerics;
using System.Text;
using System.Text.RegularExpressions;

sealed partial class Proof
{
    readonly List<(string Name, Slot Slot, int Bits)> _commandInputs = [];

    // Presentation only. The original unconstrained query must have failed.
    // Never use a restricted query to prove an obligation or populate the cache.
    void PreferSmallInputs(string inputs, Dictionary<int, (string Answer, string Model)> answers)
    {
        // For a workflow keep the complete history in the model request.
        // Only constrain numeric payloads, never tags or object identities.
        var words = _machine == null ? _inputs : _commandInputs;
        if (!EvidenceRules.SmallInputs(_s.Nested, _s.Quantifiers.Count, _s.MixedTheory, words.Count)
            || words.Any(i => !EvidenceRules.SimpleWord(i.Slot.Type != null && !TimeType(i.Slot.Type), i.Slot.Number == NumberKind.Bits, i.Bits))
            || _machine == null && inputs != string.Join(" ", words.Select(i => i.Name))) return;

        BigInteger? Size(string model)
        {
            BigInteger size = 0;
            foreach (var (name, slot, bits) in words)
            {
                var m = Regex.Match(model, @"\(" + Regex.Escape(name) + @"\s+(#x[0-9a-f]+|#b[01]+)\)");
                if (!m.Success || Literal(m.Groups[1].Value) is not BigInteger value) return null;
                size += slot.Signed ? QueryRules.Magnitude((ulong)value, bits) : value;
            }
            return size;
        }

        // One bounded follow-up process, even if several branches fail.
        var trials = new List<int>();
        var script = new StringBuilder();
        foreach (var (index, (answer, model)) in answers)
        {
            if (answer != "sat" || !(Size(model) > 0)) continue;
            if (trials.Count == 0)
                script.Append("(set-option :produce-models true)\n(set-option :timeout 25)\n").Append(_s.Defs);
            var o = _obligations[index];
            foreach (int bound in new[] { 0, 1, 2 })
            {
                script.Append($"(push)\n(assert (and {o.Path.Smt} (not {o.Prop.Smt})))\n");
                foreach (var (name, slot, bits) in words)
                {
                    string upper = $"(bvule {name} (_ bv{bound} {bits}))";
                    string range = !slot.Signed || bound == 0 ? upper
                        : $"(or {upper} (bvuge {name} {Smt.Const(QueryRules.NegativeBound(bound, bits), bits).Smt}))";
                    script.Append($"(assert {range})\n");
                }
                script.Append($"(echo \"#{trials.Count}\")\n(check-sat)\n(get-value ({ModelTerms(inputs, index)}))\n(pop)\n");
                trials.Add(index);
            }
            if (trials.Count >= 9) break;
        }
        if (trials.Count == 0) return;
        try
        {
            var ids = Enumerable.Range(0, trials.Count).ToList();
            var candidates = Solve(script.ToString(), ids, null, out string? error, ids.ToHashSet());
            if (error != null) return;
            foreach (var (trial, candidate) in candidates)
            {
                int index = trials[trial];
                if (QueryRules.CanRefine(candidate.Answer, Size(candidate.Model) < Size(answers[index].Model)))
                    answers[index] = candidate;
            }
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException or System.ComponentModel.Win32Exception)
        {
            // The initial counterexample remains valid if refinement is unavailable.
        }
    }
}
