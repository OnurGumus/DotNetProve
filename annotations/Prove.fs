// The marks dotnet-prove looks for, by name: copy this file first in the
// compile order of the project that holds your F# specs. In
// the global namespace: Prove.Assume is found as "Prove::Assume", so Prove
// can't be nested in a module.
namespace global

open System
open System.Runtime.CompilerServices

[<AttributeUsage(AttributeTargets.Method)>]
type ProveAttribute() = inherit Attribute()

[<AttributeUsage(AttributeTargets.Method ||| AttributeTargets.Constructor)>]
type ProveFailsAttribute(reason: string | null) =
    inherit Attribute()
    new() = ProveFailsAttribute(null)
    member _.Reason = reason

// Its span and array inputs never overlap, nor are one array (an API
// that requires that).
[<AttributeUsage(AttributeTargets.Method)>]
type SeparateInputsAttribute() = inherit Attribute()

// Prove that no allowed input reaches an allocation.
[<AttributeUsage(AttributeTargets.Method ||| AttributeTargets.Constructor)>]
type NoAllocAttribute() = inherit Attribute()

// NoInlining: fsc inlines an empty method, and the call is the mark.
[<AbstractClass; Sealed>]
type Prove =
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    static member Assume(c: bool) = ()

    // A decreasing measure for a recursive function or an annotated loop.
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    static member Decreases(measure: int64) = ()

    // Permit writes to [fromInclusive, toExclusive) in a method or loop.
    [<System.Diagnostics.Conditional("CONTRACTS_FULL"); MethodImpl(MethodImplOptions.NoInlining)>]
    static member Modifies(array: 'T[], fromInclusive: int, toExclusive: int) = ()

    // A postcondition: every byte occurs as often as on entry.
    [<System.Diagnostics.Conditional("CONTRACTS_FULL"); MethodImpl(MethodImplOptions.NoInlining)>]
    static member EnsuresPermutation(a: byte[]) = ()

    // At the start of a while or for body, followed by Decreases.
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    static member Invariant(condition: bool) = ()

// The caller supplies a Dictionary or HashSet using the default key comparer.
[<AttributeUsage(AttributeTargets.Parameter)>]
type DefaultComparerAttribute() = inherit Attribute()

// Opt out of --fsharp-purity for a method or property with intentional effects.
[<AttributeUsage(AttributeTargets.Method ||| AttributeTargets.Property)>]
type ImpureAttribute() = inherit Attribute()
