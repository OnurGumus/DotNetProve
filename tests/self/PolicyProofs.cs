using System.Reflection;
using static System.Reflection.Metadata.ILOpCode;

static partial class CallerProofs
{
    // Compare the F# policy with the original C# order, even for overlapping flags.
#if SELF_PROOF
    [Prove]
#endif
    public static bool StatusPrecedence(bool exact, bool conditional, bool bounded, bool skipped,
        bool dependency, bool unknown, bool refuted)
    {
        string expected = exact ? (conditional ? "conditional" : "proved")
            : bounded ? "bounded"
            : skipped ? "skipped"
            : dependency ? "dependency_unproved"
            : unknown ? "unknown"
            : refuted ? "refuted" : "error";
        return OutcomePolicy.Status(exact, conditional, bounded, skipped, dependency, unknown, refuted) == expected;
    }

#if SELF_PROOF
    // A refutation mixed with an undecided obligation cannot justify
    // inference or an expected failure. A dependency needs a reason.
    [Prove]
    public static bool FailureEvidence(bool refuted, bool dependency, bool reason, bool unknown)
    {
        bool infer = ProofRules.CanInfer(true, "refuted", refuted, unknown);
        bool expected = ProofRules.ExpectedFailure(refuted, reason, dependency, unknown);
        if (unknown) return !infer && !expected;
        if (refuted) return infer && expected;
        return !infer && expected == (reason && dependency);
    }

    // A call in a Requires expression can itself call a helper past
    // that helper's entry block. Both still run on the admitted inputs.
    [Prove]
    public static bool InlineChecks(bool alloc, bool overflow, int pc, int end)
    {
        var flags = (alloc ? BodyChecks.NoAlloc : 0) | (overflow ? BodyChecks.NoOverflow : 0);
        var entry = ProofRules.ChecksAt(flags, pc, end);
        var nested = ProofRules.ChecksAt(entry, 0, 0);
        if (!alloc && !overflow) return entry == BodyChecks.None && nested == entry;
        if (nested != entry || (entry & (BodyChecks.NoAlloc | BodyChecks.NoOverflow)) != flags) return false;
        return pc < end ? entry == (flags | BodyChecks.Preconditions) : entry == flags;
    }

    // A speculative run can defer an unresolved check. At the same
    // reachable site outside speculation it must produce an obligation.
    [Prove]
    public static bool PendingObligation(bool proved, bool reachable, int depth)
    {
        Prove.Assume(depth > 0);
        var trial = ProofRules.Obligation(proved, !reachable, depth);
        var live = ProofRules.Obligation(proved, !reachable, 0);
        if (reachable && !proved)
            return trial == ObligationAction.Doubt && live == ObligationAction.Record;
        return trial == ObligationAction.Discard && live == ObligationAction.Discard;
    }

    // A history and a worker schedule need the same concrete state.
    [Prove]
    public static bool ConcreteTrace(int statics, int calls, bool bounded, int quantified, int values, int memory)
    {
        Prove.Assume(statics >= 0 && calls >= 0 && quantified >= 0 && values >= 0 && memory >= 0);
        bool history = ProofRules.ConcreteMachine(statics, calls, bounded, quantified, values, memory);
        bool schedule = WorkerRules.ConcreteExecution(statics, calls, bounded, quantified, values, memory);
        if (history != schedule) return false;
        if (ProofRules.AbstractComparison(true, calls, values, memory)) return !history;
        return history == (!bounded && statics + (long)quantified == 0);
    }

    [Prove]
    public static bool InductionEntry(int stack, int depth, int constructors, int indices, bool initializer, bool measured)
    {
        Prove.Assume(stack >= 0 && depth >= 0 && constructors >= 0 && indices >= 0);
        bool loop = ProofRules.LoopContext(stack, depth, constructors, indices, initializer);
        bool recurse = ExecutionRules.CheckMeasure(true, true, depth, measured);
        if (depth > 0) return !loop && !recurse;
        return recurse != measured && loop == (!initializer && (long)stack + constructors + indices == 0);
    }

    // Include starts with the dictionary default. A witness in any alias
    // case settles reachability, even after an inconclusive solver answer.
    [Prove]
    public static bool AliasCoverage(string first, string second, string third)
    {
        var reach = InputCases.Union(default, SolverProtocol.Coverage(first));
        reach = InputCases.Union(reach, SolverProtocol.Coverage(second));
        reach = InputCases.Union(reach, SolverProtocol.Coverage(third));
        if (first == "sat" || second == "sat" || third == "sat")
            return reach == Reachability.Possible;
        if (first == "unsat" && second == "unsat" && third == "unsat")
            return reach == Reachability.Impossible;
        return reach == Reachability.Unknown;
    }

    // A guard can reject inputs in just one arrangement. Combine each
    // side of the guard before deciding whether it is redundant.
    [Prove]
    public static bool AliasGuard(string rejectSame, string rejectDistinct, string acceptSame, string acceptDistinct)
    {
        var reject = InputCases.Union(SolverProtocol.Coverage(rejectSame), SolverProtocol.Coverage(rejectDistinct));
        var accept = InputCases.Union(SolverProtocol.Coverage(acceptSame), SolverProtocol.Coverage(acceptDistinct));
        return ProofRules.Redundant(reject, accept) ==
            (rejectSame == "unsat" && rejectDistinct == "unsat" && (acceptSame == "sat" || acceptDistinct == "sat"));
    }

    // An impossible rejection alone could mean there are no inputs.
    [Prove]
    public static bool RedundantGuard(string reject, string accept)
    {
        bool redundant = ProofRules.Redundant(SolverProtocol.Coverage(reject), SolverProtocol.Coverage(accept));
        return redundant == (accept == "sat" && reject == "unsat");
    }

    [Prove]
    public static bool CoverageSeverity(string answer, bool rule)
    {
        var reach = SolverProtocol.Coverage(answer);
        if (reach == Reachability.Possible)
            return !ProofRules.ErrorDiagnostic("PROVE005") && !ProofRules.ErrorDiagnostic("PROVE006");
        if (reach == Reachability.Impossible)
            return ProofRules.ErrorDiagnostic(rule ? "PROVE008" : "PROVE004");
        return ProofRules.ErrorDiagnostic(rule ? "PROVE009" : "PROVE007");
    }

    // Each wave uses all available slots until either jobs or work
    // runs out. Only one worker may execute user code during replay.
    [Prove]
    public static bool ProofWave(int jobs, int pending, bool replay)
    {
        Prove.Assume(jobs > 0 && pending > 0);
        int workers = ProofRules.WorkerCount(jobs, pending, replay);
        if (replay) return workers == 1;
        int idle = jobs - workers;
        int queued = pending - workers;
        return idle >= 0 && queued >= 0 && (idle == 0 || queued == 0);
    }

    // An explicit preference wins over either default. Even an opt-in
    // cannot make a typed, mixed or quantified input a simple word.
    [Prove]
    public static bool SmallWitness(bool specified, bool enabled, bool compare, bool concurrent,
        bool nested, int quantified, bool mixed, int count, bool typed, bool integer, int bits)
    {
        bool prefer = EvidenceRules.PreferSmall(specified, enabled, compare, concurrent);
        bool inputs = EvidenceRules.SmallInputs(nested, quantified, mixed, count);
        bool word = EvidenceRules.SimpleWord(typed, integer, bits);
        if (prefer != (specified ? enabled : compare || concurrent)) return false;
        if (nested || quantified != 0 || mixed || typed || !integer) return !(inputs && word);
        return (inputs && word) == (count >= 1 && count <= 4 && bits >= 1 && bits <= 64);
    }

    // Two calls can share an explanation but need separate MSBuild
    // diagnostics so both source locations are navigable.
    [Prove]
    public static bool RepeatedFailure(bool repeated, bool sameCaller, bool sameRequirement, bool enabled, bool invariant)
    {
        bool text = EvidenceRules.Duplicate(repeated, false, sameCaller, sameRequirement);
        bool build = EvidenceRules.Duplicate(repeated, true, sameCaller, sameRequirement);
        bool explain = EvidenceRules.Explain(enabled, invariant, repeated);
        if (!repeated) return !text && !build && explain == (enabled && !invariant);
        return text && !explain && build == (sameCaller && sameRequirement);
    }

    [Prove]
    public static bool MethodCandidate(int rva, int flags, int methods, int owners)
    {
        bool instance = (flags & (int)MethodAttributes.Static) == 0;
        bool infer = CandidateRules.Target(rva, flags, false, methods, owners);
        bool discover = CandidateRules.Target(rva, flags, true, methods, owners);
        if (rva == 0 || (flags & (int)MethodAttributes.SpecialName) != 0) return !infer && !discover;
        return infer == CandidateRules.Comparison(instance, methods, owners)
            && discover == CandidateRules.Comparison(false, methods, owners);
    }

    // Discovery adds string arguments and void results. An array is
    // only an input, while every scalar works in both positions.
    [Prove]
    public static bool CandidateSignature(string type, bool discovery)
    {
        bool input = CandidateRules.InputType(type, discovery);
        bool result = CandidateRules.ResultType(type, discovery);
        if (type == "Void") return !input && result == discovery;
        if (type == "String") return input == discovery && !result;
        if (type == "Byte[]" || type == "Int32[]" || type == "Int64[]") return input && !result;
        // Inference accepts Boolean and fixed-width 32/64-bit integers.
        // Native integers have no fixed size, even on a 32/64-bit host.
        bool candidate = CandidateRules.Scalar(type);
        bool supported = PrimitiveRules.Integral(type) && (type == "Boolean" || PrimitiveRules.FixedBytes(type) >= 4);
        return input == result && result == candidate && candidate == supported;
    }

    // Inference only uses equal-width operands. Unsigned division and
    // remainder appear in traces but are outside the candidate language.
    [Prove]
    public static bool ArithmeticCandidate(int count, int left, int right, string op)
    {
        bool observe = CandidateRules.ObserveArithmetic(count, left, right, op);
        bool trace = ExecutionRules.TraceArithmetic(op);
        bool render = SuggestionRules.ArithmeticSymbol(op) != "";
        if (render != (trace && op != "bvudiv" && op != "bvurem")) return false;
        if (op == "bvudiv" || op == "bvurem") return trace && !observe;
        if (trace != (ExecutionRules.CanWrap(op) || op == "bvsdiv" || op == "bvsrem")) return false;
        bool width = ExecutionRules.ObserveConstant(0, true, false, false, left);
        return observe == (trace && count < 12 && width && left == right);
    }

    [Prove]
    public static bool EntryConstants(int count, bool root, bool discovery, bool entry, int bits)
    {
        bool observe = ExecutionRules.ObserveConstant(count, root, discovery, entry, bits);
        if (count >= 10 || !root && !entry) return !observe;
        if (bits != 32 && bits != 64) return !observe;
        return observe == (root || discovery);
    }

    [Prove]
    public static bool ComparisonTrace(bool constant, string op)
    {
        bool trace = ExecutionRules.TraceComparison(constant, op);
        if (constant || ExecutionRules.TraceArithmetic(op)) return !trace;
        return trace == (op == "=" || op == "bvslt" || op == "bvult" || op == "bvsgt" || op == "bvugt");
    }

    // A null array may be stored in the empty region. Sharing that
    // region does not turn an empty span into a null reference.
    [Prove]
    public static bool ReferenceOperands(bool marked, bool empty, bool known, bool strings, bool list,
        bool union, bool table, bool option, bool items)
    {
        if (!ExecutionRules.NullReference(true, marked, empty, known)) return false;
        bool stored = ExecutionRules.NullReference(false, marked, empty, known);
        bool collection = ExecutionRules.ReferenceCollection(strings, list, union, table, option, items);
        if (stored != (empty && marked && known)) return false;
        return collection == (strings || list || union || table || option || items);
    }

    [Prove]
    public static bool ProductPrecision(int bits)
    {
        Prove.Assume(bits >= 1 && bits <= 64);
        int wide = ExecutionRules.ExactArithmeticWidth(bits);
        return wide >= OverflowMath.ArithmeticBits(bits, false) && wide == OverflowMath.ArithmeticBits(bits, true);
    }

    // conv.r.un followed by conv.r4 must round directly to single precision.
    [Prove]
    public static bool UnsignedPrecision(int next)
    {
        int bits = ExecutionRules.UnsignedFloatWidth(next);
        return bits == 8 * (next == (int)Conv_r4 ? sizeof(float) : sizeof(double));
    }

    [Prove]
    public static bool NativeStackBase(int op, bool local, bool logical, bool atBase)
    {
        bool keep = ExecutionRules.KeepStackAddress(op, local, logical, atBase);
        if (!local || logical || !atBase) return !keep;
        return keep == (op == (int)Conv_i || op == (int)Conv_u);
    }
#endif
}
