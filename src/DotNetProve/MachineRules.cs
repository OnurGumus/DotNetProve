using System.Diagnostics.Contracts;

enum WitnessPart { Initial, Transition, Edge, State }

// Admissible machine signatures, field encodings and evidence for finite histories.
[Pure]
static class MachineRules
{
    public static bool Spec(bool instance, int methodArity, int ownerArity, bool boolean, int count)
    {
        Contract.Ensures(Contract.Result<bool>() == (!instance && methodArity == 0 && ownerArity == 0 && boolean
            && (count == 1 || count == 2 || count == 3)));
        return boolean && count is >= 1 and <= 3 && CandidateRules.Comparison(instance, methodArity, ownerArity);
    }

    public static bool AttributeShape(int fields, bool allStrings)
    {
        Contract.Ensures(Contract.Result<bool>() == (allStrings && fields >= 2 && fields <= 3));
        return fields is 2 or 3 && allStrings;
    }

    public static bool Predicate(int count, bool observed, bool flag, bool matchingEnd)
    {
        Contract.Ensures(Contract.Result<bool>() == (count == 1 && !observed || count == 2 && observed && flag ||
            count == 3 && !observed && matchingEnd));
        return observed ? count == 2 && flag : count == 1 || count == 3 && matchingEnd;
    }

    public static bool Transition(bool instance, int arity, int count, bool returnsState, bool takesState, bool matchesCommand)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(instance || arity != 0 || count != 2 || !takesState || !returnsState || !matchesCommand)));
        return !instance && arity == 0 && count == 2 && returnsState && takesState && matchesCommand;
    }

    public static bool Initializer(bool instance, int arity, int count, bool returnsState)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(instance || arity != 0 || count != 0 || !returnsState)));
        return !instance && arity == 0 && count == 0 && returnsState;
    }

    public static bool ImmutableRecord(bool valueType, bool sealedType, int fields, bool invariant)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(valueType || !sealedType || fields <= 0 || invariant)));
        return !valueType && sealedType && fields > 0 && !invariant;
    }

    // A named case alone matches every payload. A missing payload never matches a specified zero.
    public static bool MatchesCommand(ulong expected, ulong actual, bool wildcard, bool hasPayload, ulong value, ulong payload)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(expected != actual || !wildcard && (!hasPayload || value != payload))));
        return expected == actual && (wildcard || hasPayload && value == payload);
    }

    // A negative size denotes a non-record. Union cases use 32-bit object IDs.
    public static int DomainBits(int recordBytes, bool union, int scalarBits)
    {
        Contract.Requires(recordBytes >= -1 && recordBytes <= int.MaxValue / 8);
        Contract.Ensures(recordBytes < 0 || Contract.Result<int>() == (long)recordBytes * 8);
        Contract.Ensures(recordBytes >= 0 || Contract.Result<int>() == (union ? 32 : scalarBits));
        return recordBytes >= 0 ? 8 * recordBytes : union ? 32 : scalarBits;
    }

    public static int FieldStart(int offset)
    {
        Contract.Requires(offset >= 0 && offset <= int.MaxValue / 8);
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() / 8 == offset && (Contract.Result<int>() & 7) == 0);
        return offset * 8;
    }

    public static int FieldHigh(int offset, int bits)
    {
        Contract.Requires(offset >= 0 && bits > 0);
        Contract.Requires(8L * offset + bits <= int.MaxValue);
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() + 1L == (long)offset * 8 + bits);
        return FieldStart(offset) + bits - 1;
    }

    // Enums admit unnamed bit patterns. Boolean and union fields must denote actual cases.
    public static bool NeedsMembership(bool union, bool boolean)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(!boolean && !union)));
        return union || boolean;
    }

    // Require one witness, then a proof that excluding it leaves no other possible value.
    public static bool InitialAnswer(string answer, bool excludingFirst)
    {
        Contract.Requires(answer != null);
        Contract.Ensures(Contract.Result<bool>() == (excludingFirst && answer == "unsat" || !excludingFirst && answer == "sat"));
        return SolverRules.ParseAnswer(answer!) == (excludingFirst ? SolverAnswer.Unsat : SolverAnswer.Sat);
    }

    public static bool CheckPartition(string status, bool identities)
    {
        Contract.Requires(status != null);
        Contract.Ensures(Contract.Result<bool>() == (!(status != "proved" || !identities)));
        return identities && status == "proved";
    }

    public static bool SeenAfter(bool seen, bool watching, bool matches)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(!seen && (!watching || !matches))));
        return seen || watching && matches;
    }

    // Initializer, transition, edge predicate, state predicate in obligation order.
    public static WitnessPart WitnessKind(int index, int initial, int steps, bool edge)
    {
        Contract.Requires(initial >= 0 && initial <= steps);
        Contract.Ensures((Contract.Result<WitnessPart>() == WitnessPart.Initial) == (index < initial));
        Contract.Ensures((Contract.Result<WitnessPart>() == WitnessPart.Transition) == (index >= initial && index < steps));
        Contract.Ensures((Contract.Result<WitnessPart>() == WitnessPart.Edge) == (index >= steps && edge));
        Contract.Ensures((Contract.Result<WitnessPart>() == WitnessPart.State) == (index >= steps && !edge));
        if (index < initial) return WitnessPart.Initial;
        if (index < steps) return WitnessPart.Transition;
        return edge ? WitnessPart.Edge : WitnessPart.State;
    }

    // Without a graph the final coverage check uses the whole set of reached states.
    public static bool FinalCover(bool identities, bool graph)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(graph || !identities)));
        return identities && !graph;
    }

    public static bool CandidateTransition(bool instance, int arguments, bool sameState)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(instance || arguments != 2 || !sameState)));
        return !instance && arguments == 2 && sameState;
    }

    public static bool RelevantPath(bool matches, bool payload, bool changesTarget)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(!matches && (!payload || !changesTarget))));
        return matches || payload && changesTarget;
    }
}
