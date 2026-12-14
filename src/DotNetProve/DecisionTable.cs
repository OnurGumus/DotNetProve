using System.Reflection.Metadata;

sealed partial class Proof
{
    const string RuleMarker = "Prove::Rule(String,Boolean)Void";
    sealed class Rule
    {
        public string? Name;
        public Cond Matches = Cond.False;
    }

    // Each compiled call site is a row, including sites on dead paths.
    // A row inside a branch matches only when its guard and predicate hold.
    SortedDictionary<int, Rule>? _rules;

    void StartDecisionTable(MethodRef self, MethodSignature<string> sig)
    {
        var m = self.M;
        var owner = m.R.GetMethodDefinition(self.H).GetDeclaringType();
        if (sig.Header.IsInstance || sig.GenericParameterCount != 0 ||
            m.R.GetTypeDefinition(owner).GetGenericParameters().Count != 0 ||
            sig.ReturnType is not ("Void" or "Boolean"))
            throw new Unsupported("[DecisionTable] needs a static, non-generic void or Boolean spec");
        _rules = new();
    }

    void RecordRule(Frame frame, int pc, Cond path, string? name, Cond matches)
    {
        if (!frame.Root || _rules == null || !_rules.TryGetValue(pc, out var rule))
            throw new Unsupported("call Prove.Rule directly in a [DecisionTable] spec");
        if (string.IsNullOrWhiteSpace(name) || name.Any(char.IsControl) ||
            rule.Name != null && rule.Name != name)
            throw new Unsupported("Prove.Rule needs a constant, nonempty name on one line");
        rule.Name = name;
        rule.Matches = _s.Or(rule.Matches, _s.And(path, matches));
    }

    void CheckDecisionTable(List<Return> returns)
    {
        if (_rules is not { Count: > 0 })
            throw new Unsupported("[DecisionTable] needs at least one Prove.Rule");
        // A summary may allow results no implementation can return. Such
        // results cannot witness the existential check for a reachable row.
        if (Relies.Count != 0 || _loopValues.Count != 0 || _loopMemory.Count != 0)
            throw new Unsupported("decision table reachability needs inline code without contract or loop summaries");

        Cond domain = returns.Select(r => r.Path).Aggregate(Cond.False, _s.Or);
        Cond any = Cond.False;
        foreach (var (pc, rule) in _rules)
        {
            rule.Matches = _s.And(domain, rule.Matches);
            if (rule.Matches.K == false) continue;
            foreach (var earlier in _rules.TakeWhile(p => p.Key < pc).Select(p => p.Value))
            {
                if (earlier.Matches.K == false) continue;
                _obligations.Add(new(rule.Matches, _s.Not(earlier.Matches),
                    $"decision rules '{earlier.Name}' and '{rule.Name}' overlap", Where(_self, pc), _self, pc));
            }
            any = _s.Or(any, rule.Matches);
        }
        int first = _rules.First().Key;
        _obligations.Add(new(domain, any, "no decision rule matches", Where(_self, first), _self, first));
    }
}
