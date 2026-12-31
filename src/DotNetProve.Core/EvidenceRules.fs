module DotNetProve.Core.EvidenceRules

open System.Diagnostics.Contracts

[<Pure; NoCompilerInlining>]
let internal (|PositiveUpTo|_|) (limit: int) (value: int) =
    Contract.Ensures(Contract.Result<bool>() = not (value <= 0 || value > limit))
    value > 0 && value <= limit

[<Pure>]
let SmallInputs nested quantifiers mixed count =
    Contract.Ensures(Contract.Result<bool>() = not (nested || mixed || quantifiers <> 0 || count <= 0 || count > 4))
    match count with
    | PositiveUpTo 4 -> not nested && quantifiers = 0 && not mixed
    | _ -> false

[<Pure>]
let SimpleWord typed integer bits =
    Contract.Ensures(Contract.Result<bool>() = not (typed || not integer || bits <= 0 || bits > 64))
    match bits with
    | PositiveUpTo 64 -> integer && not typed
    | _ -> false

[<Pure>]
let PreferSmall specified enabled comparison concurrent =
    Contract.Ensures(Contract.Result<bool>() = ((specified && enabled) || (not specified && (comparison || concurrent))))
    if specified then enabled else comparison || concurrent

[<Pure>]
let Duplicate sameText msbuild sameCaller sameRequirement =
    Contract.Ensures(Contract.Result<bool>() = not (not sameText || (msbuild && (not sameCaller || not sameRequirement))))
    sameText && (not msbuild || (sameCaller && sameRequirement))

[<Pure>]
let Explain enabled invariant repeated =
    Contract.Ensures(Contract.Result<bool>() = not (not enabled || invariant || repeated))
    enabled && not invariant && not repeated
