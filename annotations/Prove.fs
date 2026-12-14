// The marks dotnet-prove looks for, by name: copy this file first in the
// compile order of the project that holds your F# specs. In
// the global namespace: Prove.Assume is found as "Prove::Assume", so Prove
// can't be nested in a module.
namespace global

open System
open System.Runtime.CompilerServices

/// <summary>Checks a specification for every allowed input. A Boolean result must be true.</summary>
[<AttributeUsage(AttributeTargets.Method)>]
type ProveAttribute() = inherit Attribute()

/// <summary>Expects a counterexample. To expect a skip, prefix the reason with <c>skipped:</c> and a space.</summary>
[<AttributeUsage(AttributeTargets.Method ||| AttributeTargets.Constructor)>]
type ProveFailsAttribute(reason: string | null) =
    inherit Attribute()
    new() = ProveFailsAttribute(null)
    /// <summary>Text the expected diagnostic must contain, or null to accept any counterexample.</summary>
    member _.Reason = reason

/// <summary>Requires separate storage for span and array inputs.</summary>
[<AttributeUsage(AttributeTargets.Method)>]
type SeparateInputsAttribute() = inherit Attribute()

/// <summary>Checks that no allowed input reaches an allocation.</summary>
[<AttributeUsage(AttributeTargets.Method ||| AttributeTargets.Constructor)>]
type NoAllocAttribute() = inherit Attribute()

/// <summary>Check integer arithmetic for wraparound, even in unchecked builds.</summary>
[<AttributeUsage(AttributeTargets.Method ||| AttributeTargets.Constructor)>]
type NoOverflowAttribute() = inherit Attribute()

/// <summary>The same arguments give the same result across changes to mutable static fields.</summary>
[<AttributeUsage(AttributeTargets.Method)>]
type DeterministicAttribute() = inherit Attribute()

/// <summary>Compare two pure integer functions in the same module or type.</summary>
[<AttributeUsage(AttributeTargets.Method)>]
type EquivalentToAttribute(reference: string) =
    inherit Attribute()
    member _.Reference = reference

/// <summary>Checks that references from a ZeroCSharp object scope stay within its lifetime.</summary>
[<AttributeUsage(AttributeTargets.Method)>]
type NoEscapeAttribute() = inherit Attribute()

/// <summary>Marks assumptions and proof obligations for DotNetProve. These methods perform no runtime checks.</summary>
[<AbstractClass; Sealed>]
type Prove =
    /// <summary>Restricts the proof to paths where <paramref name="c"/> holds.</summary>
    /// <remarks>
    /// The prover takes this condition as true when checking the current method.
    /// If it appears in the method's contract block, checked callers must establish it.
    /// </remarks>
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    static member Assume(c: bool) = ()

    /// <summary>Gives a termination measure for recursion or a loop.</summary>
    /// <remarks>
    /// Use a nonnegative value that strictly decreases on each recursive call or return to the loop test.
    /// </remarks>
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    static member Decreases(measure: int64) = ()

    /// <summary>Permits a method or loop to write elements of <paramref name="array"/> in the specified range.</summary>
    /// <remarks>
    /// The range includes <paramref name="fromInclusive"/> and excludes <paramref name="toExclusive"/>.
    /// Equal bounds permit no writes. Define <c>CONTRACTS_FULL</c> to retain this call.
    /// </remarks>
    [<System.Diagnostics.Conditional("CONTRACTS_FULL"); MethodImpl(MethodImplOptions.NoInlining)>]
    static member Modifies(array: 'T[], fromInclusive: int, toExclusive: int) = ()

    /// <summary>Requires every byte value to occur as often in <paramref name="a"/> on return as it did on entry.</summary>
    /// <remarks>
    /// The check covers the whole array. Define <c>CONTRACTS_FULL</c> to retain this call.
    /// </remarks>
    [<System.Diagnostics.Conditional("CONTRACTS_FULL"); MethodImpl(MethodImplOptions.NoInlining)>]
    static member EnsuresPermutation(a: byte[]) = ()

    /// <summary>States a condition that the prover checks at the loop head.</summary>
    /// <remarks>
    /// Put invariants first in the loop body, followed by <c>Prove.Decreases</c>.
    /// For a pre-test loop, include the final test. For a range compiled with a separate
    /// empty-range check and final equality test, the condition holds at each body entry.
    /// </remarks>
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    static member Invariant(condition: bool) = ()

/// <summary>Requires the supplied dictionary or set to use the default key comparer.</summary>
[<AttributeUsage(AttributeTargets.Parameter)>]
type DefaultComparerAttribute() = inherit Attribute()

/// <summary>Excludes a method or property with intentional effects from <c>--fsharp-purity</c>.</summary>
[<AttributeUsage(AttributeTargets.Method ||| AttributeTargets.Property)>]
type ImpureAttribute() = inherit Attribute()
