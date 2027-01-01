module DotNetProve.Core.FloatRules

open System.Diagnostics.Contracts
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// Translate CLR floating-point signatures and bit patterns to SMT operations.
[<Pure; NoCompilerInlining>]
let MagnitudeMask width =
    Contract.Requires(width = 16 || width = 32 || width = 64)
    Contract.Ensures(Contract.Result<uint64>() =
        (if width = 16 then 0x7fffUL elif width = 32 then 0x7fffffffUL else 0x7fffffffffffffffUL))
    NumericModel.SignMask width - 1UL

// Half arithmetic and conversions use Single as the intermediate format.
[<Pure; NoCompilerInlining>]
let ArithmeticWidth bits =
    Contract.Requires(bits = 16 || bits = 32 || bits = 64)
    Contract.Ensures(Contract.Result<int>() = 32 || Contract.Result<int>() = 64)
    Contract.Ensures((Contract.Result<int>() = 64) = (bits = 64))
    if bits = 16 then 32 else bits

[<Pure; NoCompilerInlining>]
let Format width =
    Contract.Ensures(Contract.Result<string>() =
        (if width = 16 then "5 11" elif width = 32 then "8 24" elif width = 64 then "11 53" else ""))
    match width with
    | 16 | 32 | 64 -> NumericModel.FloatFormat width
    | _ -> ""

[<Pure; NoCompilerInlining>]
let PredicateSignature boolean (arg: string) =
    Contract.Requires(arg <> null)
    Contract.Ensures(Contract.Result<bool>() =
        (boolean && (arg = "System.Half" || arg = "Double" || arg = "Single")))
    match arg with
    | "Single" | "Double" | "System.Half" -> boolean
    | _ -> false

[<Pure; NoCompilerInlining>]
let PredicateName (name: string) =
    Contract.Requires(name <> null)
    Contract.Ensures(Contract.Result<bool>() =
        (name = "IsPositive" || name = "IsNegative" || name = "IsZero" || name = "IsSubnormal" ||
         name = "IsNormal" || name = "IsFinite" || name = "IsNegativeInfinity" ||
         name = "IsPositiveInfinity" || name = "IsInfinity" || name = "IsNaN"))
    match name with
    | "IsNaN" | "IsInfinity" | "IsPositiveInfinity" | "IsNegativeInfinity" | "IsFinite"
    | "IsNormal" | "IsSubnormal" | "IsZero" | "IsNegative" | "IsPositive" -> true
    | _ -> false

[<Pure>]
let ConversionOperator (name: string) =
    Contract.Requires(name <> null)
    Contract.Ensures(Contract.Result<bool>() =
        (name = "op_CheckedExplicit" || name = "op_Implicit" || name = "op_Explicit"))
    match name with
    | "op_Explicit" | "op_Implicit" | "op_CheckedExplicit" -> true
    | _ -> false

[<Pure>]
let ValidOperands leftFloat (leftWidth: int) binary rightFloat (rightWidth: int) =
    Contract.Ensures(Contract.Result<bool>() = not (not leftFloat || binary && (not rightFloat || leftWidth <> rightWidth)))
    leftFloat && (not binary || rightFloat && leftWidth = rightWidth)

[<Pure; NoCompilerInlining>]
let ArithmeticOperator (name: string) =
    Contract.Requires(name <> null)
    Contract.Ensures((Contract.Result<string>() = "bvadd") = (name = "op_Addition"))
    Contract.Ensures((Contract.Result<string>() = "bvsub") = (name = "op_Subtraction"))
    Contract.Ensures((Contract.Result<string>() = "bvmul") = (name = "op_Multiply"))
    Contract.Ensures((Contract.Result<string>() = "bvsdiv") = (name = "op_Division"))
    Contract.Ensures((Contract.Result<string>() = "bvsrem") = (name = "op_Modulus"))
    Contract.Ensures(if name = "op_Addition" || name = "op_Subtraction" || name = "op_Multiply" ||
                        name = "op_Division" || name = "op_Modulus"
                     then Contract.Result<string>() <> "" else Contract.Result<string>() = "")
    match name with
    | "op_Addition" -> "bvadd"
    | "op_Subtraction" -> "bvsub"
    | "op_Multiply" -> "bvmul"
    | "op_Division" -> "bvsdiv"
    | "op_Modulus" -> "bvsrem"
    | _ -> ""

// Saturating casts to signed types use the most negative bit pattern.
[<Pure; NoCompilerInlining>]
let SaturationMinimum bits signed =
    Contract.Requires(bits = 32 || bits = 64)
    Contract.Ensures(Contract.Result<uint64>() =
        (if not signed then 0UL elif bits = 32 then 0x80000000UL else 0x8000000000000000UL))
    IntegerConversions.Minimum bits signed

[<Pure; NoCompilerInlining>]
let CanConvertToInteger bits check =
    Contract.Ensures(Contract.Result<bool>() = not (not check && bits <> 32 && bits <> 64))
    check || bits = 32 || bits = 64

[<Pure>]
let ConversionOpcode floating unsigned =
    Contract.Ensures(Contract.Result<string>() = "to_fp" || Contract.Result<string>() = "to_fp_unsigned")
    Contract.Ensures((Contract.Result<string>() = "to_fp") = (floating || not unsigned))
    if not floating && unsigned then "to_fp_unsigned" else "to_fp"
