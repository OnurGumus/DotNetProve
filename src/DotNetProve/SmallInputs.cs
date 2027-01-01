using System.Numerics;
using System.Text;
using System.Text.RegularExpressions;

sealed partial class Proof
{
    // Numbers and string lengths in a history's commands.
    readonly List<(string Name, int Bits, bool Signed)> _commandInputs = [];

    // Presentation only. The original unconstrained query must have failed.
    // Never use a restricted query to prove an obligation or populate the cache.
    void PreferSmallInputs(string inputs, Dictionary<int, (string Answer, string Model)> answers)
    {
        if (_machine != null)
        {
            foreach (int index in answers.Where(a => a.Value.Answer == "sat").Select(a => a.Key).Order().Take(3).ToList())
                if (SmallHistory(index, inputs) is { } model) answers[index] = ("sat", model);
            return;
        }
        var words = _inputs;
        if (!EvidenceRules.SmallInputs(_s.Nested, _s.Quantifiers.Count, _s.MixedTheory, words.Count)
            || words.Any(i => !EvidenceRules.SimpleWord(i.Slot.Type != null && !TimeRules.IsTimeType(i.Slot.Type), i.Slot.Number == NumberKind.Bits, i.Bits))
            || inputs != string.Join(" ", words.Select(i => i.Name))) return;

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

    static string AtMost((string Name, int Bits, bool Signed) word, int bound)
    {
        string upper = $"(bvule {word.Name} (_ bv{bound} {word.Bits}))";
        return !word.Signed || bound == 0 ? $"(assert {upper})\n"
            : $"(assert (or {upper} (bvuge {word.Name} {Smt.Const(QueryRules.NegativeBound(bound, word.Bits), word.Bits).Smt})))\n";
    }

    // Keep the complete history in the model request. Only constrain numbers
    // and text lengths, never tags or object identities.
    string? SmallHistory(int index, string inputs)
    {
        if (_s.Nested || _s.MixedTheory || _s.Quantifiers.Count != 0 || _commandInputs.Count == 0) return null;
        var o = _obligations[index];
        string start = $"(set-option :produce-models true)\n(set-option :timeout {ShortTimeout * 1000})\n(set-option :rlimit {SmallWork})\n{_s.Defs}" +
            $"(assert (and {o.Path.Smt} (not {o.Prop.Smt})))\n";
        string? found = null;
        bool answered = false;
        int unanswered = 0;
        // Smaller values only make the report easier to read. Where the
        // solver counts its work, spend no more on them than reaching the
        // goal did. Each round costs about as much as the one before.
        long allowance = Math.Max(_goalWork, SmallWork), spent = 0, last = 0;
        // Bound everything at once. If one value has to be large, for example
        // a date, shrink what remains one value at a time.
        if (Try("", bound => string.Concat(_commandInputs.Select(word => AtMost(word, bound)))) != null) return found;
        if (!answered) return null;
        string kept = "";
        foreach (var word in _commandInputs.Take(12))
        {
            // Each unanswered check has used its whole work limit. On a
            // history this hard the remaining values would cost the same.
            if (unanswered >= SmallUnanswered || _goalWork > 0 && spent + last > allowance) break;
            if (Try(kept, bound => AtMost(word, bound)) is { } bounds) kept += bounds;
        }
        return found;

        // Presentation only, so an unknown or failed answer changes nothing.
        string? Try(string kept, Func<int, string> limit)
        {
            int[] bounds = [0, 1, 2, 8];
            var script = new StringBuilder(start).Append(kept);
            for (int i = 0; i < bounds.Length; i++)
                script.Append($"(push)\n{limit(bounds[i])}(echo \"#{i}\")\n(check-sat)\n(get-value ({ModelTerms(inputs, index)}))\n(pop)\n");
            script.Append(NoWorkLimit);
            var ids = Enumerable.Range(0, bounds.Length).ToList();
            try
            {
                long before = _solver.Work;
                var trials = Solve(script.ToString(), ids, null, out string? error, ids.ToHashSet());
                spent += last = _solver.Work - before;
                if (error != null) return null;
                answered |= trials.Values.Any(t => t.Answer != "unknown");
                unanswered += trials.Values.Count(t => t.Answer == "unknown");
                foreach (int i in ids)
                    if (trials[i].Answer == "sat")
                    {
                        found = trials[i].Model;
                        return limit(bounds[i]);
                    }
            }
            catch (Exception ex) when (ex is IOException or UnauthorizedAccessException or System.ComponentModel.Win32Exception) { }
            return null;
        }
    }

    // The solver work that the questions about a reachability goal used in
    // the current check, or zero when it is not counted.
    long _goalWork;
    const int SmallWork = 10_000_000;
    // Two rounds of four checks that all ran out of work.
    const int SmallUnanswered = 8;
}
