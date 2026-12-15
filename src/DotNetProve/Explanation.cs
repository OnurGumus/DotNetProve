using System.Numerics;
using System.Reflection.Metadata;
using System.Text.RegularExpressions;

// A fork shares its history. At a join keep exactly the same selector as
// Merge's ITEs. Following it backwards in the final model excludes untaken
// branches, even when both sides wrote the same value.
sealed class ProofPath(ProofPath? previous, PathStep? step = null, Cond? selector = null, ProofPath? alternative = null)
{
    public static readonly ProofPath Start = new(null);
    public readonly ProofPath? Previous = previous, Alternative = alternative;
    public readonly Cond? Selector = selector;
    public readonly PathStep? Step = step;
}
sealed record PathStep(int Pc, string Kind, Val? Value = null, Val? Left = null, Val? Right = null,
    int Index = -1, Slot? Type = null, Cond? Comparison = null);
sealed record Explanation(string input, List<ExplanationStep> steps);
sealed record ExplanationStep(string kind, int? line, string detail);

sealed partial class Module
{
    // Only consulted on failure, after SourceAt has opened the matching PDB.
    public string? LocalName(MethodDefinitionHandle method, int pc, int index)
    {
        if (_pdb == null) return null;
        try
        {
            foreach (var handle in _pdb.GetLocalScopes(method))
            {
                var scope = _pdb.GetLocalScope(handle);
                if (pc < scope.StartOffset || pc >= scope.EndOffset) continue;
                foreach (var variable in scope.GetLocalVariables())
                {
                    var local = _pdb.GetLocalVariable(variable);
                    if (local.Index == index && !local.Attributes.HasFlag(LocalVariableAttributes.DebuggerHidden))
                        return _pdb.GetString(local.Name);
                }
            }
        }
        catch (BadImageFormatException) { }
        return null;
    }
}

sealed partial class Proof
{
    public bool Explain;
    Slot? _returnType;
    public List<Explanation>? Explanations { get; private set; }
    int _pathNodes;
    const int MaxNodes = 96;

    void Record(State state, PathStep step)
    {
        if ((step.Value ?? step.Left) is { } v && (v.Number != NumberKind.Bits || v.Width is not (32 or 64))) return;
        state.Trace = ++_pathNodes <= MaxNodes ? new(state.Trace, step) : null;
    }

    ProofPath? JoinPaths(Cond selector, ProofPath? yes, ProofPath? no)
    {
        if (selector.K is bool k) return k ? yes : no;
        return yes == null || no == null || ++_pathNodes > MaxNodes ? null : new(yes, null, selector, no);
    }

    // Request existing terms only, in the same get-value as the witness.
    // No assertions or solver calls are added. The small-input pass must
    // request them too, since its winning model replaces the original one.
    bool CanExplain(int index) => Explain && index < 16 && _s.Quantifiers.Count == 0 && !_s.Nested
        && _obligations[index].Trace != null;

    string ModelTerms(string inputs, int index)
    {
        if (_concurrent != null) return ScheduleTerms(index);
        if (IsComparison(index)) inputs += $" actual{index} reference{index}";
        if (!CanExplain(index)) return inputs;
        var obligation = _obligations[index];
        var names = new HashSet<string>();
        var seen = new HashSet<ProofPath>();
        void Visit(ProofPath? node)
        {
            if (node == null || !seen.Add(node)) return;
            if (node.Selector != null) names.Add(node.Selector.Smt);
            if (node.Step is { } step && (step.Comparison == null || step.Comparison == obligation.Prop))
            {
                Add(step.Left);
                Add(step.Right);
                Add(step.Value);
            }
            Visit(node.Previous);
            Visit(node.Alternative);
        }
        void Add(Val? v)
        {
            // Inputs are already requested. Other values can include
            // internal representations with no corresponding SMT symbol.
            if (v is { K: null } && Regex.IsMatch(v.Smt, @"^(?:t|result)[0-9]+$")) names.Add(v.Smt);
        }
        Visit(obligation.Trace);
        return names.Count == 0 ? inputs : inputs + " " + string.Join(" ", names);
    }

    void ExplainFailure(Obligation o, string model, string shown)
    {
        if (o.AtMethod != _self || Explanations?.Count >= 4 || _code.SourceAt(_self.H, 0) is not { } start) return;
        int? Line(int pc) => pc >= 0 && _code.SourceAt(_self.H, pc) is { } at && at.File == start.File ? at.Line : null;
        var values = new Dictionary<string, string>();
        foreach (Match m in Regex.Matches(model, @"\(([\w$]+)\s+(true|false|#x[0-9a-f]+|#b[01]+|\(_ bv\d+ \d+\))\)"))
            values[m.Groups[1].Value] = m.Groups[2].Value;
        BigInteger? Read(Val? v, bool signed)
        {
            if (v == null) return null;
            BigInteger? raw = v.K is ulong k ? k : values.TryGetValue(v.Smt, out string? lit) ? Literal(lit) : null;
            if (raw == null || raw < 0 || raw >= BigInteger.One << v.Width) return null;
            return signed ? ConstantBits.SignExtend((ulong)raw.Value, v.Width) : raw.Value;
        }
        bool? Signed(Val? v)
        {
            if (v == null) return null;
            if (v.Smt.StartsWith("result")) return _returnType?.Signed;
            foreach (var input in _inputs)
                if (input.Name == v.Smt && input.Bits == v.Width) return input.Slot.Signed;
            return null;
        }

        var path = new Stack<PathStep>();
        for (var node = o.Trace; node != null;)
        {
            if (node.Step != null) path.Push(node.Step);
            if (node.Selector == null) node = node.Previous;
            else
            {
                if (!values.TryGetValue(node.Selector.Smt, out string? b) || b is not ("true" or "false")) return;
                node = b == "true" ? node.Previous : node.Alternative;
            }
        }
        var steps = new List<ExplanationStep>();
        while (path.TryPop(out var s))
        {
            int? line = Line(s.Pc);
            if (s.Kind == "Requires") steps.Add(new("Requires", line, "assumed"));
            else if (s.Kind == "Branch")
            {
                if (Line(s.Index) is int dest && dest != line) steps.Add(new("Branch", line, $"→ line {dest}"));
            }
            else if (s.Comparison != null)
            {
                // Only a direct comparison of the failed property. Compilers
                // also emit inverted comparisons for branches and negations.
                if (s.Comparison != o.Prop) continue;
                bool signed = s.Kind == "=" ? Signed(s.Left) ?? Signed(s.Right) ?? true : !s.Kind.StartsWith("bvu");
                string op = s.Kind switch { "bvsgt" or "bvugt" => ">", "bvslt" or "bvult" => "<", _ => "==" };
                if (Read(s.Left, signed) is BigInteger a && Read(s.Right, signed) is BigInteger b)
                    steps.Add(new("Compare", line, $"{a} {op} {b} → false"));
            }
            else if (s.Left != null && s.Value != null)
            {
                // Unchecked add/sub/mul have no signedness in IL. Use a
                // directly receiving slot when known and label the view.
                bool? arithmetic = s.Value.View switch {
                    IntegerView.Signed => true, IntegerView.Unsigned => false, _ => null
                };
                bool? known = s.Type?.Signed ?? arithmetic ?? s.Kind switch {
                    "bvudiv" or "bvurem" => false, "bvsdiv" or "bvsrem" => true,
                    _ => path.TryPeek(out var next) && next.Value == s.Value ? next.Type?.Signed : Signed(s.Left) ?? Signed(s.Right)
                };
                bool signed = known ?? true;
                if (Read(s.Left, signed) is not BigInteger a || Read(s.Right, signed) is not BigInteger b ||
                    Read(s.Value, signed) is not BigInteger result) continue;
                string op = s.Kind switch { "bvadd" => "+", "bvsub" => "-", "bvmul" => "*",
                    "bvsdiv" or "bvudiv" => "/", _ => "%" };
                if (op is "/" or "%" && (b.IsZero || b == -1 && a == -(BigInteger.One << (s.Value.Width - 1)))) return;
                BigInteger exact = op switch { "+" => a + b, "-" => a - b, "*" => a * b, "/" => a / b, _ => a % b };
                string type = (signed ? "Int" : "UInt") + s.Value.Width;
                string view = known == null && (a.Sign < 0 || b.Sign < 0 || exact != result) ? $" (as {type})" : "";
                steps.Add(new("Evaluate", line, $"{a} {op} {b} = {exact}{view}"));
                if (exact != result)
                {
                    if (s.Type != null)
                    {
                        // A checked failure has no runtime return value.
                        if (s.Pc != o.AtPc || o.What != "overflows (checked arithmetic)") return;
                        steps.Add(new("Overflow", line, $"{exact} is outside the {type} range"));
                        break;
                    }
                    steps.Add(new("Overflow", line, $"{type} wraps to {result}"));
                }
            }
            else if (s.Type is { Kind: 's', Type: null or "Boolean" } slot && Read(s.Value, slot.Signed) is BigInteger value)
            {
                string? name = s.Kind switch {
                    "Local" => _code.LocalName(_self.H, s.Pc, s.Index),
                    "Argument" => InputName(_parameters.Names[s.Index]),
                    _ => "result"
                };
                var text = slot.Type == "Boolean" ? (value.IsZero ? "false" : "true") : value.ToString();
                if (!string.IsNullOrEmpty(name)) steps.Add(new(s.Kind, line, $"{name} = {text}"));
            }
        }
        var kind = o.What.StartsWith("breaks its Ensures") ? "Ensures"
            : o.What.StartsWith("fails a Contract.Assert") ? "Assert" : "Failure";
        steps.Add(new(kind, Line(o.AtPc), kind == "Failure" ? o.What : "false"));
        (Explanations ??= []).Add(new(shown, steps));
    }
}
