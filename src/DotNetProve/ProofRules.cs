using System;
using System.Diagnostics.Contracts;

// Inline calls inherit the caller's checks. A callee's contract,
// constructor replay for an input, or invariant check isn't an inline call.
[Flags]
enum BodyChecks { None = 0, NoAlloc = 1, NoOverflow = 2, Preconditions = 4, NoThrow = 8, TypedThrows = 16 }
enum ObligationAction { Discard, Doubt, Record }

[Pure]
static class ProofRules
{
    // The IL constant is an unsigned bit pattern. Reject negative Int32
    // bounds before narrowing the path, including after a valid bound.
    public static int MergeBound(int previous, ulong candidate)
    {
        Contract.Requires(previous >= 0);
        Contract.Ensures((Contract.Result<int>() == -1) == (candidate > int.MaxValue));
        Contract.Ensures(candidate > int.MaxValue ||
            (Contract.Result<int>() >= 0 && Contract.Result<int>() <= previous &&
             (ulong)Contract.Result<int>() <= candidate &&
             (Contract.Result<int>() == previous || (ulong)Contract.Result<int>() == candidate)));

        return candidate > int.MaxValue ? -1 : Math.Min(previous, (int)candidate);
    }

    public static BodyChecks ChecksAt(BodyChecks inherited, int pc, int end)
    {
        Contract.Ensures((Contract.Result<BodyChecks>() & ~BodyChecks.Preconditions) ==
            (inherited & ~BodyChecks.Preconditions));
        Contract.Ensures(((Contract.Result<BodyChecks>() & BodyChecks.Preconditions) != 0) ==
            ((inherited & BodyChecks.Preconditions) != 0 || inherited != BodyChecks.None && pc < end));
        return inherited != BodyChecks.None && pc < end ? inherited | BodyChecks.Preconditions : inherited;
    }

    public static ObligationAction Obligation(bool knownTrue, bool unreachable, int quiet)
    {
        Contract.Ensures((Contract.Result<ObligationAction>() == ObligationAction.Discard) == (knownTrue || unreachable));
        Contract.Ensures((Contract.Result<ObligationAction>() == ObligationAction.Doubt) ==
            (!knownTrue && !unreachable && quiet > 0));
        Contract.Ensures((Contract.Result<ObligationAction>() == ObligationAction.Record) ==
            (!knownTrue && !unreachable && quiet <= 0));
        if (knownTrue || unreachable) return ObligationAction.Discard;
        return quiet > 0 ? ObligationAction.Doubt : ObligationAction.Record;
    }

    public static bool BlocksCaller(int callerWidth, int calleeWidth, string result, bool contract, bool boundary)
    {
        Contract.Requires(result != null);
        Contract.Ensures(!Contract.Result<bool>() ==
            (callerWidth != calleeWidth || result == "proved" || !contract && !boundary));
        return callerWidth == calleeWidth && (contract || boundary) && result != "proved";
    }

    public static bool CanInfer(bool requested, string result, bool refuted, bool unknown)
    {
        Contract.Requires(result != null);
        Contract.Ensures(!Contract.Result<bool>() == (!requested || result != "proved" && (!refuted || unknown)));
        return requested && (result == "proved" || refuted && !unknown);
    }

    public static bool ExpectedFailure(bool refuted, bool reason, bool dependency, bool unknown)
    {
        Contract.Ensures(!Contract.Result<bool>() == (unknown || !refuted && (!reason || !dependency)));
        return (refuted || reason && dependency) && !unknown;
    }

    public static bool Matched(int ran, bool suggest, int discovered, bool filtered)
    {
        Contract.Requires(ran >= 0 && discovered >= 0);
        Contract.Ensures(!Contract.Result<bool>() == (ran == 0 && (!suggest || filtered && discovered == 0)));
        return ran != 0 || suggest && (discovered > 0 || !filtered);
    }

    // An abstract result can satisfy two contracts while representing
    // different concrete calls. It cannot establish a real disagreement.
    public static bool AbstractComparison(bool comparison, int contracts, int loopValues, int loopMemory)
    {
        Contract.Requires(contracts >= 0 && loopValues >= 0 && loopMemory >= 0);
        Contract.Ensures(!Contract.Result<bool>() == (!comparison || contracts == 0 && loopValues == 0 && loopMemory == 0));
        return comparison && (contracts > 0 || loopValues > 0 || loopMemory > 0);
    }

    public static bool ConcreteMachine(int statics, int contracts, bool bounded, int quantifiers, int loopValues, int loopMemory)
    {
        Contract.Ensures(!Contract.Result<bool>() ==
            (statics != 0 || contracts != 0 || bounded || quantifiers != 0 || loopValues != 0 || loopMemory != 0));
        return !bounded && (statics | contracts | quantifiers | loopValues | loopMemory) == 0;
    }

    public static bool LoopContext(int stack, int quiet, int constructing, int indices, bool initializer)
    {
        Contract.Requires(stack >= 0 && constructing >= 0 && indices >= 0);
        Contract.Ensures(!Contract.Result<bool>() ==
            (stack != 0 || quiet != 0 || constructing > 0 || indices > 0 || initializer));
        return stack == 0 && quiet == 0 && constructing == 0 && indices == 0 && !initializer;
    }

    public static bool Redundant(Reachability reject, Reachability accept)
    {
        Contract.Ensures(!Contract.Result<bool>() == (reject != Reachability.Impossible || accept != Reachability.Possible));
        return reject == Reachability.Impossible && accept == Reachability.Possible;
    }

    public static bool ErrorDiagnostic(string code)
    {
        Contract.Requires(code != null);
        Contract.Ensures(Contract.Result<bool>() ==
            (code == "PROVE004" || code == "PROVE007" || code == "PROVE008" || code == "PROVE009"));
        return code is "PROVE004" or "PROVE007" or "PROVE008" or "PROVE009";
    }

    public static int WorkerCount(int jobs, int pending, bool replay)
    {
        Contract.Requires(jobs > 0 && pending > 0);
        Contract.Ensures(Contract.Result<int>() > 0 && Contract.Result<int>() <= pending && Contract.Result<int>() <= jobs);
        Contract.Ensures(replay ? Contract.Result<int>() == 1 :
            Contract.Result<int>() == jobs || Contract.Result<int>() == pending);
        return replay ? 1 : Math.Min(jobs, pending);
    }
}
