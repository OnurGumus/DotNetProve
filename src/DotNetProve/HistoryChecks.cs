using System.Diagnostics.Contracts;

// Validate the record encoding and the evidence used to close a history search.
[Pure]
static class HistoryChecks
{
    public static int StateWidth(int bytes, bool union, int scalar)
    {
        Contract.Ensures(Contract.Result<int>() == (bytes < -1 || bytes > int.MaxValue / 8 ? -1 : bytes == -1 ? (union ? 32
            : scalar) : bytes * 8));
        return bytes is < -1 or > int.MaxValue / 8 ? -1 : MachineRules.DomainBits(bytes, union, scalar);
    }

    public static int RecordWidth(int bytes)
    {
        Contract.Ensures((Contract.Result<int>() == -1) == (bytes <= 0 || bytes > int.MaxValue / 8));
        Contract.Ensures(Contract.Result<int>() == -1 || Contract.Result<int>() > 0 && Contract.Result<int>() ==
            (long)bytes * 8);
        return bytes > 0 ? StateWidth(bytes, false, 0) : -1;
    }

    // The last bit must be inside the record, even for the final field.
    public static int FieldEnd(int offset, int bits, int bytes)
    {
        Contract.Ensures((Contract.Result<int>() == -1) == (bits <= 0 || bits > 64 || offset < 0 || bytes <= 0 || bytes >
            int.MaxValue / 8 || (long)offset * 8 + bits > (long)bytes * 8));
        Contract.Ensures(Contract.Result<int>() == -1 || Contract.Result<int>() >= 0 && Contract.Result<int>() + 1L ==
            (long)offset * 8 + bits);
        if (offset < 0 || bits is < 1 or > 64 || 8L * offset + bits > RecordWidth(bytes)) return -1;
        return MachineRules.FieldHigh(offset, bits);
    }

    public static int FieldLow(int end, int bits)
    {
        Contract.Requires(bits >= 1 && bits <= 64);
        Contract.Requires(end >= bits - 1 && end < int.MaxValue);
        Contract.Ensures(Contract.Result<int>() >= 0 && (long)Contract.Result<int>() + bits == end + 1L);
        return end + 1 - bits;
    }

    public static ulong Member(ulong value, int bits)
    {
        Contract.Requires(bits > 0 && bits <= 64);
        Contract.Ensures(Contract.Result<ulong>() == (value & ConstantBits.Mask(bits)));
        Contract.Ensures((Contract.Result<ulong>() >> (bits - 1)) <= 1);
        return ConstantEvaluator.Normalize(value, bits);
    }

    public static bool FieldAllowed(int actual, int expected, int offset, int bytes)
    {
        Contract.Ensures(Contract.Result<bool>() == (actual == expected && actual >= 1 && actual <= 64 && offset >= 0 &&
            bytes <= int.MaxValue / 8 && 8L * offset + actual <= 8L * bytes));
        return actual == expected && FieldEnd(offset, actual, bytes) >= 0;
    }

    public static bool Predicate(bool state, int count, bool observed, bool flag, bool matches)
    {
        Contract.Ensures(Contract.Result<bool>() == (state && (observed ? count == 2 && flag : count == 1 || count == 3 &&
            matches)));
        return state && MachineRules.Predicate(count, observed, flag, matches);
    }

    public static bool CompatibleContracts(bool transition, bool explicitSpec, bool predicate)
    {
        Contract.Ensures(!Contract.Result<bool>() == (transition || explicitSpec && predicate));
        return !transition && (!explicitSpec || !predicate);
    }

    public static bool ValidInitial(bool failed, string answer, bool excluding)
    {
        Contract.Ensures(Contract.Result<bool>() == (!failed && (excluding ? answer == "unsat" : answer == "sat")));
        return !failed && MachineRules.InitialAnswer(answer, excluding);
    }

    // After checking initialization, rebase the first predicate obligation.
    public static int TransitionChecks(int steps, int initial)
    {
        Contract.Requires(initial >= 0 && steps >= initial);
        Contract.Ensures(Contract.Result<int>() >= 0 && (long)Contract.Result<int>() + initial == steps);
        Contract.Ensures(Contract.Result<int>() == 0 ||
            MachineRules.WitnessKind(steps - 1, initial, steps, false) == WitnessPart.Transition);
        return steps - initial;
    }

    // A positive answer supplies a successor, zero closes a node, negative is inconclusive.
    public static int Successor(string answer)
    {
        Contract.Ensures((Contract.Result<int>() == 1) == (answer == "sat"));
        Contract.Ensures((Contract.Result<int>() == 0) == (answer == "unsat"));
        Contract.Ensures((Contract.Result<int>() == -1) == (answer != "sat" && answer != "unsat"));
        return SolverProtocol.Coverage(answer) switch
        {
            Reachability.Possible => 1, Reachability.Impossible => 0, _ => -1
        };
    }

    public static bool SourceCover(bool identities, bool graph)
    {
        Contract.Ensures(Contract.Result<bool>() == (identities && graph));
        Contract.Ensures(!(Contract.Result<bool>() && MachineRules.FinalCover(identities, graph)));
        return identities && !MachineRules.FinalCover(identities, graph);
    }

    public static bool CanRefine(int round, int limit)
    {
        Contract.Ensures(Contract.Result<bool>() == (round >= 0 && round < limit));
        return round >= 0 && round < limit;
    }

    public static bool RefinementProgress(bool initial, bool state)
    {
        Contract.Ensures(!Contract.Result<bool>() == (!initial && !state));
        return initial || state;
    }

    public static bool IncludeCommand(WitnessPart kind)
    {
        Contract.Ensures(Contract.Result<bool>() == (kind == WitnessPart.Transition || kind == WitnessPart.Edge));
        return kind is WitnessPart.Transition or WitnessPart.Edge;
    }
}
