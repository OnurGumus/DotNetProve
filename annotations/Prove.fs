// The marks dotnet-prove looks for, by name: copy this file first in the
// compile order of the project that holds your F# specs. In
// the global namespace: Prove.Assume is found as "Prove::Assume", so Prove
// can't be nested in a module.
namespace global

open System
open System.Runtime.CompilerServices

[<AttributeUsage(AttributeTargets.Method)>]
type ProveAttribute() = inherit Attribute()

[<AttributeUsage(AttributeTargets.Method)>]
type ProveFailsAttribute(reason: string) =
    inherit Attribute()
    new() = ProveFailsAttribute(null)
    member _.Reason = reason

// Its span and array inputs never overlap, nor are one array (an API
// that requires that).
[<AttributeUsage(AttributeTargets.Method)>]
type SeparateInputsAttribute() = inherit Attribute()

// NoInlining: fsc inlines an empty method, and the call is the mark.
[<AbstractClass; Sealed>]
type Prove =
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    static member Assume(c: bool) = ()

    // In a recursive function's contract block: a measure that each call
    // to itself makes smaller, and never below 0, so the recursion ends.
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    static member Decreases(measure: int64) = ()
