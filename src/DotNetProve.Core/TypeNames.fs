module DotNetProve.Core.TypeNames

open System.Diagnostics.Contracts
#if SELF_PROOF
open DotNetProve.Core.SelfProof
#endif
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// A dependency can share a facade's simple name and supply its own primitive types.
#if SELF_PROOF
[<NoThrow>]
#endif
[<Pure>]
let FrameworkReference source token =
    Contract.Ensures(Contract.Result<bool>() =
        ((token = "B77A5C561934E089" && source = "mscorlib") ||
         (token = "7CEC85D7BEA7798E" && source = "System.Private.CoreLib") ||
         (token = "CC7B13FFCD2DDD51" && source = "netstandard") ||
         (token = "B03F5F7F11D50A3A" && source = "System.Runtime")))
    match source with
    | "System.Runtime" -> token = "B03F5F7F11D50A3A"
    | "netstandard" -> token = "CC7B13FFCD2DDD51"
    | "mscorlib" -> token = "B77A5C561934E089"
    | "System.Private.CoreLib" -> token = "7CEC85D7BEA7798E"
    | _ -> false

#if SELF_PROOF
[<NoThrow>]
#endif
[<Pure; NoCompilerInlining>]
let StartsName previous =
    Contract.Ensures(Contract.Result<bool>() =
        (previous = '/' || previous = '.' || previous = '<' || previous = ','))
    match previous with
    | '/' | '.' | '<' | ',' -> true
    | _ -> false

#if CONTRACTS_FULL
[<NoCompilerInlining>]
let private matchesPrefix (key: string) (prefix: string) =
    Contract.ForAll(0, prefix.Length, fun i -> key[i] <> '(' && prefix[i] = key[i])
#endif

// Method keys include parameter and return types after the first '('.
#if SELF_PROOF
[<NoThrow>]
#endif
[<Pure>]
let Short (key: string) =
    Contract.Requires(not (isNull key))
    Contract.Ensures(Contract.Result<string>().Length <= key.Length)
    Contract.Ensures(Contract.Result<string>().Length = key.Length || key[Contract.Result<string>().Length] = '(')
#if CONTRACTS_FULL
    Contract.Ensures(matchesPrefix key (Contract.Result<string>()))
#endif
    match key.IndexOf '(' with
    | -1 -> key
    | index -> key.Substring(0, index)
