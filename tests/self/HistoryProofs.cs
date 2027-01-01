#if SELF_PROOF
static partial class CallerProofs
{
    // A well-formed attribute chooses exactly one of the three predicate
    // signatures. The reader must be able to take parameters[0] safely.
    [Prove]
    public static bool HistorySignature(int fields, bool strings, int count, bool state, bool flag, bool sameEnd,
        bool instance, int arity, int owner, bool boolean)
    {
        bool spec = MachineRules.Spec(instance, arity, owner, boolean, count);
        if (spec && (count < 1 || count > 3)) return false;
        bool accepted = spec && MachineRules.AttributeShape(fields, strings) &&
            HistoryChecks.Predicate(state, count, fields == 3, flag, sameEnd);
        if (instance || arity != 0 || owner != 0 || !boolean || !strings || !state) return !accepted;
        return count switch
        {
            1 => accepted == (fields == 2),
            2 => accepted == (fields == 3 && flag),
            3 => accepted == (fields == 2 && sameEnd),
            _ => !accepted
        };
    }

    // Discovery may offer a candidate before the command type is known.
    // Every usable step must survive that screen and have a command slot.
    [Prove]
    public static bool HistoryMethods(bool instance, int arity, int count, bool returnsState, bool takesState, bool command)
    {
        bool candidate = MachineRules.CandidateTransition(instance, count, takesState && returnsState);
        bool step = MachineRules.Transition(instance, arity, count, returnsState, takesState, command);
        bool start = MachineRules.Initializer(instance, arity, count, returnsState);
        if (instance || !returnsState) return !start && !step && !candidate;
        if (start != (arity == 0 && count == 0)) return false;
        if (count != 2 || !takesState) return !candidate && !step;
        return candidate && step == (arity == 0 && command);
    }

    [Prove]
    public static bool HistoryContracts(bool step, bool predicate)
    {
        // Workflow discovery does not execute a separate predicate.
        if (HistoryChecks.CompatibleContracts(step, false, predicate) != !step) return false;
        return HistoryChecks.CompatibleContracts(step, true, predicate) == !(step || predicate);
    }

    [Prove]
    public static bool HistoryRecord(bool valueType, bool closed, int fields, bool invariant, bool union, bool boolean)
    {
        bool record = MachineRules.ImmutableRecord(valueType, closed, fields, invariant);
        if (fields < 1 || invariant || valueType)
        {
            if (record) return false;
        }
        else if (record != closed) return false;
        // Only the remaining scalar case (an enum) admits unnamed values.
        return !MachineRules.NeedsMembership(union, boolean) == (!union && !boolean);
    }

    // Slice a packed record using the same high and low endpoints as the
    // decoder. A field ending exactly at the record boundary still fits.
    [Prove]
    public static bool HistorySlice(int actual, int expected, int offset, int bytes)
    {
        int high = HistoryChecks.FieldEnd(offset, actual, bytes);
        if (!HistoryChecks.FieldAllowed(actual, expected, offset, bytes))
            return high < 0 || actual != expected;
        int low = HistoryChecks.FieldLow(high, actual);
        return low == 8L * offset && high < HistoryChecks.RecordWidth(bytes) && high - low + 1 == expected;
    }

    // Project enum constants to their stored width, including sign-extended
    // literals. A second trip through the decoder cannot change a member.
    [Prove]
    public static bool HistoryMember(ulong value, int bits)
    {
        Prove.Assume(bits >= 1 && bits <= 64);
        ulong member = HistoryChecks.Member(value, bits);
        ulong mask = ulong.MaxValue >> (64 - bits);
        return mask == ConstantBits.Mask(bits) && member == ConstantEvaluator.Normalize(value, bits) &&
            member == (value & mask) && member <= mask && HistoryChecks.Member(member, bits) == member;
    }

    // The first model supplies a state. A second model after exclusion
    // would make the initializer ambiguous. A failed query supplies neither.
    [Prove]
    public static bool HistoryInitial(string answer, bool failed)
    {
        bool first = HistoryChecks.ValidInitial(failed, answer, false);
        bool unique = HistoryChecks.ValidInitial(failed, answer, true);
        if (failed) return !first && !unique;
        int next = HistoryChecks.Successor(answer);
        if (answer == "sat") return first && !unique && next > 0;
        if (answer == "unsat") return !first && unique && next == 0;
        return !first && !unique && next < 0;
    }

    // Moving the predicate past initialization changes its index, never
    // the reported failing operation or the length of the replay prefix.
    [Prove]
    public static bool HistoryWitness(int index, int initial, int steps, bool edge)
    {
        Prove.Assume(index >= 0 && initial >= 0 && initial <= steps);
        var part = MachineRules.WitnessKind(index, initial, steps, edge);
        bool append = HistoryChecks.IncludeCommand(part);
        if (index < initial) return !append;
        int checks = HistoryChecks.TransitionChecks(steps, initial);
        if (MachineRules.WitnessKind(index - initial, 0, checks, edge) != part) return false;
        return append == (index < steps || edge);
    }

    // A request for a specific value, even zero, needs a payload. Once
    // observed, the flag must survive every subsequent command.
    [Prove]
    public static bool HistoryObserved(ulong tag, ulong actual, bool wildcard, bool hasPayload, ulong value,
        ulong payload, bool seen, bool watching)
    {
        bool matches = MachineRules.MatchesCommand(tag, actual, wildcard, hasPayload, value, payload);
        bool after = MachineRules.SeenAfter(seen, watching, matches);
        if (seen) return after;
        if (!watching || tag != actual) return !after;
        if (wildcard) return after;
        return after == (hasPayload && payload == value);
    }

    // A payload can also affect the destination of a workflow path.
    [Prove]
    public static bool HistoryPath(bool matches, bool payload, bool changesTarget)
    {
        bool keep = MachineRules.RelevantPath(matches, payload, changesTarget);
        if (matches) return keep;
        return keep == (payload && changesTarget);
    }

    // Graphs check coverage per source, plain searches at the end. Only
    // a successful search on identities may trigger a partition check.
    [Prove]
    public static bool HistoryCover(string status, bool identities, bool graph)
    {
        bool source = HistoryChecks.SourceCover(identities, graph);
        bool final = MachineRules.FinalCover(identities, graph);
        if (source && final || (source || final) != identities) return false;
        if (identities && source != graph) return false;
        return MachineRules.CheckPartition(status, identities) == (status == "proved" && (source || final));
    }

    [Prove]
    public static bool HistoryRefinement(int round, int limit, bool initial, bool state)
    {
        bool retry = HistoryChecks.CanRefine(round, limit) && HistoryChecks.RefinementProgress(initial, state);
        if (round < 0 || !initial && !state) return !retry;
        return retry == (round + 1L <= limit);
    }
}
#endif
