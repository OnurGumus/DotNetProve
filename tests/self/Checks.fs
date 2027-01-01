// Keep the self-proof markers internal. The C# proof project supplies
// its own global attributes from annotations/Prove.cs.
module internal DotNetProve.Core.SelfProof

open System

[<AttributeUsage(AttributeTargets.Method)>]
type NoOverflowAttribute() = inherit Attribute()

[<AttributeUsage(AttributeTargets.Method)>]
type DeterministicAttribute() = inherit Attribute()

[<AttributeUsage(AttributeTargets.Method)>]
type NoAllocAttribute() = inherit Attribute()

[<AttributeUsage(AttributeTargets.Method)>]
type NoThrowAttribute() = inherit Attribute()

[<AttributeUsage(AttributeTargets.Method)>]
type EquivalentToAttribute(reference: string) =
    inherit Attribute()
    member _.Reference = reference
