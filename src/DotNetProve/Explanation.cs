using System.Globalization;
using System.Numerics;
using System.Reflection;
using System.Reflection.Metadata;
using System.Text.Json.Serialization;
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
// Keep scalar values as strings. A JavaScript client cannot round-trip every Int64.
sealed record ExplanationArgument(string name, string type, string value,
    [property: JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)] ListValueModel? tree = null);
sealed record Explanation(string input, List<ExplanationStep> steps, List<ExplanationArgument>? arguments, bool testableSpec);
sealed record ExplanationBinding(string name, string value);
sealed record ExplanationStep(string kind, int? line, string detail, int? column, int? endLine, int? endColumn,
    [property: JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)]
    ExplanationBinding? binding = null);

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
        if (_obligations[index].SetupArguments is { Length: > 0 } args)
            inputs += " " + string.Join(" ", args.Select(a => a.Name));
        if (HasComparedValues(index)) inputs += $" actual{index} reference{index}";
        if (_readPaths.Count != 0) inputs += " " + string.Join(" ", _readPaths.Values.Select(p => p.Smt).Distinct());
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

    // Only offer a complete argument list, in signature order. Never infer missing
    // values from a rendered counterexample (which can contain truncated arrays).
    List<ExplanationArgument>? ScalarArguments(Dictionary<string, string> values)
    {
        var method = _code.R.GetMethodDefinition(_self.H);
        if (!method.Attributes.HasFlag(MethodAttributes.Static) || _deterministic) return null;
        var types = method.DecodeSignature(new TypeText(_code), null).ParameterTypes;
        var names = ParameterNames(_code, method);
        if (names.Count != types.Length || _parameters.Names?.Length != types.Length) return null;
        var args = new List<ExplanationArgument>();
        for (int i = 0; i < types.Length; i++)
        {
            string type = types[i];
            if (_parameters.Slots[i].Kind is 'l' or 'R' && _listExample != null &&
                _listExample.Inputs.TryGetValue("fs_" + _parameters.Names[i][3..], out var list))
            {
                args.Add(new(names[i], type, ListText(list), list));
                continue;
            }
            if (type is not ("Int32" or "UInt32" or "Int64" or "UInt64" or "Boolean")
                || !values.TryGetValue(_parameters.Names[i], out string? literal)
                || Literal(literal) is not BigInteger raw) return null;
            var slot = _parameters.Slots[i];
            if (raw < 0 || raw >= BigInteger.One << slot.Bits || type == "Boolean" && raw > 1) return null;
            string value = type == "Boolean" ? (raw.IsZero ? "false" : "true")
                : (slot.Signed ? ConstantBits.SignExtend((ulong)raw, slot.Bits) : raw).ToString(CultureInfo.InvariantCulture);
            args.Add(new(names[i], type, value));
        }
        return args;
    }

    void ExplainFailure(Obligation o, string model, string shown)
    {
        if (o.AtMethod != _self || Explanations?.Count >= 4 || _code.SourceAt(_self.H, 0) is not { } start) return;
        // The editor has the matching source snapshot, including unsaved changes.
        // Never read source files named by the assembly's debug information here.
        SourceSpan? Point(int pc) => pc >= 0 && _code.SpanAt(_self.H, pc) is { } at && at.file == start.File ? at : null;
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
        for (var node = _listExample == null ? o.Trace : null; node != null;)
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
            var point = Point(s.Pc);
            int? line = point?.line;
            ExplanationStep Step(string kind, string detail) =>
                new(kind, line, detail, point?.column, point?.endLine, point?.endColumn);
            if (s.Kind == "Requires") steps.Add(Step("Requires", "assumed"));
            else if (s.Kind == "Branch")
            {
                if (Point(s.Index)?.line is int dest && dest != line) steps.Add(Step("Branch", $"→ line {dest}"));
            }
            else if (s.Comparison != null)
            {
                // Only a direct comparison of the failed property. Compilers
                // also emit inverted comparisons for branches and negations.
                if (s.Comparison != o.Prop) continue;
                bool signed = s.Kind == "=" ? Signed(s.Left) ?? Signed(s.Right) ?? true : !s.Kind.StartsWith("bvu");
                string op = s.Kind switch { "bvsgt" or "bvugt" => ">", "bvslt" or "bvult" => "<", _ => "==" };
                if (Read(s.Left, signed) is BigInteger a && Read(s.Right, signed) is BigInteger b)
                    steps.Add(Step("Compare", $"{a} {op} {b} → false"));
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
                steps.Add(Step("Evaluate", $"{a} {op} {b} = {exact}{view}"));
                if (exact != result)
                {
                    if (s.Type != null)
                    {
                        // A checked failure has no runtime return value.
                        if (s.Pc != o.AtPc || o.What != "overflows (checked arithmetic)") return;
                        steps.Add(Step("Overflow", $"{exact} is outside the {type} range"));
                        break;
                    }
                    steps.Add(Step("Overflow", $"{type} wraps to {result}"));
                }
            }
            else if (s.Type is { Kind: 's', Type: null or "Boolean" } slot && Read(s.Value, slot.Signed) is BigInteger value)
            {
                string? name = s.Kind switch {
                    "Local" => _code.LocalName(_self.H, s.Pc, s.Index),
                    "Argument" => InputName(_parameters.Names[s.Index]),
                    _ => "result"
                };
                var text = slot.Type == "Boolean" ? (value.IsZero ? "false" : "true") : value.ToString(CultureInfo.InvariantCulture);
                if (!string.IsNullOrEmpty(name))
                    steps.Add(Step(s.Kind, $"{name} = {text}") with { binding = new(name, text) });
            }
        }
        var kind = o.What.StartsWith("breaks its Ensures") ? "Ensures"
            : o.What.StartsWith("fails a Contract.Assert") ? "Assert" : "Failure";
        var failure = Point(o.AtPc);
        steps.Add(new(kind, failure?.line, kind == "Failure" ? o.What : "false",
            failure?.column, failure?.endLine, failure?.endColumn));
        var arguments = ScalarArguments(values);
        // Unquote emits string literals, so it cannot reproduce arbitrary
        // sharing of equal text across fields. The replay worker can.
        bool testableSpec = o.What == "returns false" && arguments is { Count: > 0 }
            && (_listExample == null || _stringIdentityTests == 0)
            && !_requiresRewriter && Relies.Count == 0 && _rules == null
            && _code.HasAttribute(_self.H, "ProveAttribute") && IsPublic(_self)
            && (_code.R.GetTypeDefinition(_code.R.GetMethodDefinition(_self.H).GetDeclaringType()).Attributes
                & TypeAttributes.VisibilityMask) == TypeAttributes.Public;
        (Explanations ??= []).Add(new(shown, steps, arguments, testableSpec));
    }
}
