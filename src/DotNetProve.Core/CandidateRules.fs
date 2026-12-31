module DotNetProve.Core.CandidateRules

open System.Diagnostics.Contracts
open System.Reflection
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

[<Pure; NoCompilerInlining>]
let Comparison instance methodArity ownerArity =
    Contract.Ensures(Contract.Result<bool>() = not (instance || methodArity <> 0 || ownerArity <> 0))
    not instance && methodArity = 0 && ownerArity = 0

// Discovery can inspect instance methods. Inference requires a static target.
[<Pure>]
let Target rva flags discovery methodArity ownerArity =
    Contract.Ensures(Contract.Result<bool>() =
        not (rva = 0 || flags &&& 0x800 <> 0 || (not discovery && flags &&& 0x10 = 0) ||
             methodArity <> 0 || ownerArity <> 0))
    let instance = flags &&& int MethodAttributes.Static = 0
    rva <> 0 && flags &&& int MethodAttributes.SpecialName = 0 &&
        Comparison (instance && not discovery) methodArity ownerArity

[<Pure; NoCompilerInlining; CompiledName("Scalar")>]
let (|Scalar|_|) (name: string) =
    Contract.Requires(not (isNull name))
    Contract.Ensures(Contract.Result<bool>() =
        (name = "Boolean" || name = "Int32" || name = "UInt32" || name = "Int64" || name = "UInt64"))
    match name with
    | "Int32" | "Int64" | "UInt32" | "UInt64" | "Boolean" -> true
    | _ -> false

[<Pure>]
let ResultType (name: string) discovery =
    Contract.Requires(not (isNull name))
    Contract.Ensures(Contract.Result<bool>() =
        (name = "Boolean" || name = "Int32" || name = "UInt32" || name = "Int64" || name = "UInt64" ||
         (name = "Void" && discovery)))
    match name with
    | Scalar -> true
    | "Void" -> discovery
    | _ -> false

[<Pure>]
let InputType (name: string) discovery =
    Contract.Requires(not (isNull name))
    Contract.Ensures(Contract.Result<bool>() =
        (name = "Boolean" || name = "Int32" || name = "UInt32" || name = "Int64" || name = "UInt64" ||
         name = "Int32[]" || name = "Int64[]" || name = "Byte[]" || (name = "String" && discovery)))
    match name with
    | Scalar | "Int32[]" | "Int64[]" | "Byte[]" -> true
    | "String" -> discovery
    | _ -> false

// Only collect operations that the source renderer can express.
[<Pure>]
let ObserveArithmetic count left right (op: string) =
    Contract.Requires(not (isNull op))
    Contract.Ensures(Contract.Result<bool>() =
        (count < 12 && ((left = 32 && right = 32) || (left = 64 && right = 64)) &&
         (op = "bvadd" || op = "bvsub" || op = "bvmul" || op = "bvsdiv" || op = "bvsrem")))
    count < 12 && (left = 32 || left = 64) && right = left && SuggestionRules.ArithmeticSymbol op <> ""
