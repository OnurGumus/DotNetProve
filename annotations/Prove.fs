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

/// <summary>Expects a counterexample, or a specific skip when the reason starts with <c>skipped:</c>.</summary>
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

// NoInlining: fsc inlines an empty method, and the call is the mark.
/// <summary>Marks assumptions and proof obligations for DotNetProve. These methods perform no runtime checks.</summary>
[<AbstractClass; Sealed>]
type Prove =
    /// <summary>Restricts the proof to paths where <paramref name="c"/> holds.</summary>
    /// <remarks>
    /// The prover assumes this condition without checking it. The method does nothing at run time.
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

    /// <summary>States a condition that must hold before each loop test, including the final test.</summary>
    /// <remarks>
    /// Put invariants first in the loop body, followed by <c>Prove.Decreases</c>.
    /// </remarks>
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    static member Invariant(condition: bool) = ()

/// <summary>Requires the supplied dictionary or set to use the default key comparer.</summary>
[<AttributeUsage(AttributeTargets.Parameter)>]
type DefaultComparerAttribute() = inherit Attribute()

/// <summary>Excludes a method or property with intentional effects from <c>--fsharp-purity</c>.</summary>
[<AttributeUsage(AttributeTargets.Method ||| AttributeTargets.Property)>]
type ImpureAttribute() = inherit Attribute()
