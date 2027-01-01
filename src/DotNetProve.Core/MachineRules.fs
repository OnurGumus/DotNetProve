namespace global

type WitnessPart = Initial = 0 | Transition = 1 | Edge = 2 | State = 3

namespace DotNetProve.Core

open System.Diagnostics.Contracts
open DotNetProve.Core.EvidenceRules
open DotNetProve.Core.OutcomePolicy
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

module MachineRules =
    [<Pure>]
    let Spec instance methodArity ownerArity boolean count =
        Contract.Ensures(Contract.Result<bool>() =
            (not instance && methodArity = 0 && ownerArity = 0 && boolean &&
             (count = 1 || count = 2 || count = 3)))
        match count with
        | PositiveUpTo 3 -> boolean && CandidateRules.Comparison instance methodArity ownerArity
        | _ -> false

    [<Pure>]
    let AttributeShape fields allStrings =
        Contract.Ensures(Contract.Result<bool>() = (allStrings && fields >= 2 && fields <= 3))
        match fields with
        | 2 | 3 -> allStrings
        | _ -> false

    // State, state with a seen flag, or a transition between two states.
    [<Pure; NoCompilerInlining>]
    let Predicate count observed flag matchingEnd =
        Contract.Ensures(Contract.Result<bool>() =
            ((count = 1 && not observed) || (count = 2 && observed && flag) ||
             (count = 3 && not observed && matchingEnd)))
        match count, observed with
        | 1, false -> true
        | 2, true -> flag
        | 3, false -> matchingEnd
        | _ -> false

    [<Pure; NoCompilerInlining>]
    let CandidateTransition instance arguments sameState =
        Contract.Ensures(Contract.Result<bool>() = not (instance || arguments <> 2 || not sameState))
        not instance && arguments = 2 && sameState

    [<Pure>]
    let Transition instance arity count returnsState takesState matchesCommand =
        Contract.Ensures(Contract.Result<bool>() =
            not (instance || arity <> 0 || count <> 2 || not takesState || not returnsState || not matchesCommand))
        arity = 0 && matchesCommand && CandidateTransition instance count (returnsState && takesState)

    [<Pure>]
    let Initializer instance arity count returnsState =
        Contract.Ensures(Contract.Result<bool>() = not (instance || arity <> 0 || count <> 0 || not returnsState))
        not instance && arity = 0 && count = 0 && returnsState

    [<Pure>]
    let ImmutableRecord valueType sealedType fields invariant =
        Contract.Ensures(Contract.Result<bool>() = not (valueType || not sealedType || fields <= 0 || invariant))
        not valueType && sealedType && fields > 0 && not invariant

    // A named case matches any payload. Missing and zero are distinct.
    [<Pure>]
    let MatchesCommand (expected: uint64) actual wildcard hasPayload (value: uint64) payload =
        Contract.Ensures(Contract.Result<bool>() =
            not (expected <> actual || (not wildcard && (not hasPayload || value <> payload))))
        expected = actual && (wildcard || (hasPayload && value = payload))

    // A negative size denotes a non-record. Union cases use 32-bit object IDs.
    [<Pure; NoCompilerInlining>]
    let DomainBits recordBytes union scalarBits =
        Contract.Requires(recordBytes >= -1 && recordBytes <= System.Int32.MaxValue / 8)
        Contract.Ensures(recordBytes < 0 || int64 (Contract.Result<int>()) = int64 recordBytes * 8L)
        Contract.Ensures(recordBytes >= 0 || Contract.Result<int>() = (if union then 32 else scalarBits))
        if recordBytes >= 0 then 8 * recordBytes elif union then 32 else scalarBits

    [<Pure; NoCompilerInlining>]
    let FieldStart offset =
        Contract.Requires(offset >= 0 && offset <= System.Int32.MaxValue / 8)
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() / 8 = offset &&
            Contract.Result<int>() &&& 7 = 0)
        offset * 8

    [<Pure; NoCompilerInlining>]
    let FieldHigh offset bits =
        Contract.Requires(offset >= 0 && bits > 0)
        Contract.Requires(8L * int64 offset + int64 bits <= int64 System.Int32.MaxValue)
        Contract.Ensures(Contract.Result<int>() >= 0 &&
            int64 (Contract.Result<int>()) + 1L = int64 offset * 8L + int64 bits)
        FieldStart offset + bits - 1

    // Enums admit unnamed bit patterns. Booleans and unions need actual cases.
    [<Pure>]
    let NeedsMembership union boolean =
        Contract.Ensures(Contract.Result<bool>() = not (not boolean && not union))
        union || boolean

    // Require one witness, then rule out every other possible value.
    [<Pure; NoCompilerInlining>]
    let InitialAnswer (answer: string) excludingFirst =
        Contract.Requires(not (isNull answer))
        Contract.Ensures(Contract.Result<bool>() =
            ((excludingFirst && answer = "unsat") || (not excludingFirst && answer = "sat")))
        SolverRules.ParseAnswer answer = (if excludingFirst then SolverAnswer.Unsat else SolverAnswer.Sat)

    [<Pure>]
    let CheckPartition (status: string) identities =
        Contract.Requires(not (isNull status))
        Contract.Ensures(Contract.Result<bool>() = not (status <> "proved" || not identities))
        match status with
        | ExactProof -> identities
        | _ -> false

    [<Pure>]
    let SeenAfter seen watching matches =
        Contract.Ensures(Contract.Result<bool>() = not (not seen && (not watching || not matches)))
        seen || (watching && matches)

    // The solver lists initializer and transition checks before predicate checks.
    [<Pure; NoCompilerInlining>]
    let WitnessKind index initial steps edge =
        Contract.Requires(initial >= 0 && initial <= steps)
        Contract.Ensures((Contract.Result<WitnessPart>() = WitnessPart.Initial) = (index < initial))
        Contract.Ensures((Contract.Result<WitnessPart>() = WitnessPart.Transition) = (index >= initial && index < steps))
        Contract.Ensures((Contract.Result<WitnessPart>() = WitnessPart.Edge) = (index >= steps && edge))
        Contract.Ensures((Contract.Result<WitnessPart>() = WitnessPart.State) = (index >= steps && not edge))
        if index < initial then WitnessPart.Initial
        elif index < steps then WitnessPart.Transition
        elif edge then WitnessPart.Edge
        else WitnessPart.State

    // Without a graph, check coverage over the whole set of reached states.
    [<Pure; NoCompilerInlining>]
    let FinalCover identities graph =
        Contract.Ensures(Contract.Result<bool>() = not (graph || not identities))
        identities && not graph

    [<Pure>]
    let RelevantPath matches payload changesTarget =
        Contract.Ensures(Contract.Result<bool>() = not (not matches && (not payload || not changesTarget)))
        matches || (payload && changesTarget)
