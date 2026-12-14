using System.Collections.Immutable;

sealed partial class Proof
{
    bool _deterministic, _secondCall;
    int _secondInputStart;

    // F# stores module variables in a generated startup type. Preserve
    // the full name for the solver and shorten only the displayed witness.
    static string StaticInputLabel(string label) =>
        System.Text.RegularExpressions.Regex.Replace(label,
            @"^(first|second) call <StartupCode\$[^>]+>\.\$(.+::.+)@\d+$", "$1 call $2");

    bool ComparesCalls(int index) =>
        _comparisons?.GetValueOrDefault(index) == Comparison.Deterministic;

    // Both calls start with the same explicit arguments. Each call observes
    // its own snapshot of mutable statics and must meet its own preconditions.
    // Run the second body only after the first call's Ensures have been checked.
    void CheckDeterminism(Val[] args, ImmutableDictionary<int, string> mem, Cond entry,
        List<Return> first, string resultType, bool contracted)
    {
        _secondCall = true;
        _secondInputStart = _inputs.Count;
        _staticInputs.Clear();
        _measure = null;
        _measuredWhen = Cond.False;
        var pass = contracted ? new Pass { Where = Short(_self.Key), Result = FreshResult(resultType) } : null;
        int prior = _obligations.Count;
        var second = Run(_self, args, [], entry, mem, pass);
        // The first call already checks safety for every possible snapshot.
        // Keep the second call's guards, but don't report each fault twice.
        var defined = DefinedExecution();
        _obligations.RemoveRange(prior, _obligations.Count - prior);
        CompareReturns(first, second, resultType, Comparison.Deterministic, defined);
    }
}
