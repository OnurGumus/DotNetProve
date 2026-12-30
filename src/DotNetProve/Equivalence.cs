using System.Collections.Immutable;
using System.Numerics;
using System.Reflection.Metadata;
using System.Text.RegularExpressions;

sealed partial class Proof
{
    MethodRef? _equivalentTo;
    Slot? _comparisonType;
    enum Comparison { Equivalent, Deterministic, Mutation, MutationThrow }
    Dictionary<int, Comparison>? _comparisons;

    void CheckComparisonSignature(MethodRef self, MethodSignature<string> signature, Comparison kind)
    {
        var m = self.M;
        var method = m.R.GetMethodDefinition(self.H);
        var owner = m.R.GetTypeDefinition(method.GetDeclaringType());
        bool comparable = CandidateRules.Comparison(signature.Header.IsInstance, signature.GenericParameterCount, owner.GetGenericParameters().Count);
        if (kind == Comparison.Deterministic)
        {
            if (!comparable) throw new Unsupported("[Deterministic] needs a static, non-generic method");
            foreach (string type in signature.ParameterTypes)
                CheckDeterministicType(type, []);
            CheckDeterministicType(signature.ReturnType, [], result: true);
            _valueInputs = signature.ParameterTypes.Any(t => SlotOf(t).Kind != 's');
            return;
        }
        if (!comparable || !PrimitiveRules.Integral(signature.ReturnType) || !signature.ParameterTypes.All(PrimitiveRules.Integral))
            throw new Unsupported("[EquivalentTo] needs a static, non-generic method with integer or Boolean parameters and result");
    }

    MethodRef ResolveReference(MethodRef self, string? name, MethodSignature<string> signature)
    {
        CheckComparisonSignature(self, signature, Comparison.Equivalent);
        var m = self.M;
        var owner = m.R.GetTypeDefinition(m.R.GetMethodDefinition(self.H).GetDeclaringType());
        if (string.IsNullOrWhiteSpace(name))
            throw new Unsupported("[EquivalentTo] needs a reference method name");

        MethodRef? match = null;
        foreach (var h in owner.GetMethods())
        {
            var candidate = m.R.GetMethodDefinition(h);
            if (!m.R.StringComparer.Equals(candidate.Name, name)) continue;
            var other = candidate.DecodeSignature(new TypeText(m), null);
            if (other.Header.IsInstance || other.GenericParameterCount != 0 || other.ReturnType != signature.ReturnType
                || !other.ParameterTypes.SequenceEqual(signature.ParameterTypes)) continue;
            if (h == self.H) throw new Unsupported("[EquivalentTo] cannot compare a method with itself");
            if (match != null) throw new Unsupported($"ambiguous [EquivalentTo] reference '{name}'");
            match = world.Resolve(m, h).RequireDefinition();
        }
        return match ?? throw new Unsupported($"[EquivalentTo] needs a static '{name}' with the same signature in the same type");
    }

    // Run the reference body, not its postcondition, with the original inputs
    // and memory. Both runs share the purity frame and symbolic input names.
    // A reference Requires is an obligation, so it cannot hide a mismatch.
    void CheckEquivalent(Val[] args, ImmutableDictionary<int, string> mem, Cond entry, List<Return> actual, string resultType)
    {
        if (_entrySites.Count > 0)
            entry = _bodyPaths.Aggregate(Cond.False, _s.Or);
        var reference = _equivalentTo ?? throw new InvalidOperationException("Missing reference method.");
        var pass = Contracts(reference).Has ? new Pass { Where = Short(reference.Key), Result = FreshResult(resultType) } : null;
        var expected = Run(reference, args, [], entry, mem, pass);
        CompareReturns(actual, expected, resultType, Comparison.Equivalent, DefinedExecution());
    }

    Cond DefinedExecution(int start = 0, int? end = null)
    {
        // A failing operation has its own obligation. Never present the
        // solver's value for a division by zero as a .NET return value.
        Cond defined = Cond.True;
        for (int i = start; i < (end ?? _obligations.Count); i++)
        {
            var check = _obligations[i];
            if (check.BlocksComparison)
                defined = _s.And(defined, _s.Or(_s.Not(check.Path), check.Prop));
        }
        return defined;
    }

    void CompareReturns(List<Return> actual, List<Return> expected, string resultType, Comparison kind, Cond defined)
    {
        string difference = kind == Comparison.Deterministic ? "different results for the same arguments"
            : kind == Comparison.Mutation ? "differs from original"
            : $"differs from {Short(_equivalentTo!.Key)}";
        var slot = SlotOf(resultType);
        _comparisonType = slot.Kind == 's' ? slot with { Type = resultType } : null;
        int bits = slot.Bits;
        foreach (var left in actual)
        foreach (var right in expected)
        {
            var path = _s.And(defined, _s.And(left.Path, right.Path));
            if (path.K == false) continue;
            var a = left.RequireValue();
            var b = right.RequireValue();
            Cond same;
            if (_comparisonType == null)
                same = SameResult(a, b, resultType, left.Mem, right.Mem, path);
            else
            {
                a = _s.Resize(a, bits, false);
                b = _s.Resize(b, bits, false);
                same = _s.Compare("=", a, b);
            }
            if (same.K == true) continue;
            int index = _obligations.Count;
            (_comparisons ??= new()).Add(index, kind);
            // Name both results so the same model supplies the inputs and
            // the two outputs, even when the editor refines the witness.
            if (_comparisonType != null)
            {
                _s.Defs.Append($"(define-fun actual{index} () (_ BitVec {bits}) {a.Smt})\n");
                _s.Defs.Append($"(define-fun reference{index} () (_ BitVec {bits}) {b.Smt})\n");
            }
            _obligations.Add(new(path, same, difference, Short(_self.Key), _self, -1, Trace: left.Trace));
        }
    }

    bool IsComparison(int index) => _comparisons?.ContainsKey(index) == true;

    bool HasComparedValues(int index) => _comparisonType != null && IsComparison(index) &&
        _comparisons![index] != Comparison.MutationThrow;

    string ComparedValues(int index, string model)
    {
        if (!HasComparedValues(index)) return "";
        string? Value(string label)
        {
            var m = Regex.Match(model, $@"\({label}{index}\s+(#x[0-9a-f]+|#b[01]+|\(_ bv\d+ \d+\))\)");
            return m.Success && Literal(m.Groups[1].Value) is BigInteger value ? Shown(value, _comparisonType!) : null;
        }
        if (Value("actual") is not string a || Value("reference") is not string b) return "";
        if (_comparisons![index] == Comparison.Mutation)
            return $" (original returned {b}, mutant returned {a})";
        return _comparisons[index] == Comparison.Deterministic
            ? $" (first call returned {a}, second call returned {b})"
            : $" (returned {a}, reference returned {b})";
    }
}
