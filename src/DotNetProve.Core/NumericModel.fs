module DotNetProve.Core.NumericModel

open System
open System.Diagnostics.Contracts
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

[<Pure; NoCompilerInlining>]
let FloatFormat width =
    Contract.Requires(width = 16 || width = 32 || width = 64)
    Contract.Ensures((Contract.Result<string>() = "5 11") = (width = 16))
    Contract.Ensures((Contract.Result<string>() = "8 24") = (width = 32))
    Contract.Ensures((Contract.Result<string>() = "11 53") = (width = 64))
    match width with
    | 16 -> "5 11"
    | 32 -> "8 24"
    | _ -> "11 53"

// Fix the exponent and high fraction bit. Leave the sign and lower
// payload bits unconstrained.
[<Pure>]
let QuietNaNMask width =
    Contract.Requires(width = 16 || width = 32 || width = 64)
    Contract.Ensures(
        if width = 16 then Contract.Result<uint64>() = (ConstantBits.Mask (width - 1) ^^^ ConstantBits.Mask 9)
        elif width = 32 then Contract.Result<uint64>() = (ConstantBits.Mask (width - 1) ^^^ ConstantBits.Mask 22)
        else Contract.Result<uint64>() = (ConstantBits.Mask (width - 1) ^^^ ConstantBits.Mask 51))
    match width with
    | 16 -> 0x7e00UL
    | 32 -> 0x7fc00000UL
    | _ -> 0x7ff8000000000000UL

[<Pure; NoCompilerInlining>]
let SignMask width =
    Contract.Requires(width >= 1 && width <= 64)
    Contract.Ensures(Contract.Result<uint64>() = ConstantBits.Mask width - ConstantBits.Mask (width - 1))
    1UL <<< (width - 1)

[<Pure; NoCompilerInlining>]
let FloatOperation (op: string) =
    Contract.Requires(op <> null)
    Contract.Ensures(Contract.Result<string>() =
        (if op = "bvadd" then "add" elif op = "bvsub" then "sub"
         elif op = "bvmul" then "mul" elif op = "bvsdiv" then "div" else ""))
    match op with
    | "bvadd" -> "add"
    | "bvsub" -> "sub"
    | "bvmul" -> "mul"
    | "bvsdiv" -> "div"
    | _ -> ""

// Negating the opposite ordered test makes an unordered pair satisfy
// every .un relation.
[<Pure>]
let FloatRelation (op: string) =
    Contract.Requires(op <> null)
    Contract.Ensures(
        if op = "=" then Contract.Result<string>() = "eq"
        elif op = "bvslt" || op = "bvuge" then Contract.Result<string>() = "lt"
        elif op = "bvsgt" || op = "bvule" then Contract.Result<string>() = "gt"
        elif op = "bvsle" || op = "bvugt" then Contract.Result<string>() = "leq"
        elif op = "bvsge" || op = "bvult" then Contract.Result<string>() = "geq"
        else Contract.Result<string>() = "")
    match op with
    | "=" -> "eq"
    | "bvslt" | "bvuge" -> "lt"
    | "bvsgt" | "bvule" -> "gt"
    | "bvsle" | "bvugt" -> "leq"
    | "bvsge" | "bvult" -> "geq"
    | _ -> ""

[<Pure; NoCompilerInlining>]
let Unordered (op: string) =
    Contract.Requires(op <> null)
    Contract.Ensures(Contract.Result<bool>() = (op = "bvugt" || op = "bvult" || op = "bvuge" || op = "bvule"))
    match op with
    | "bvugt" | "bvult" | "bvuge" | "bvule" -> true
    | _ -> false

[<Pure>]
let DecimalPower digits =
    Contract.Ensures((Contract.Result<int>() = -1) = (digits > 28UL))
    Contract.Ensures(digits > 28UL || Contract.Result<int>() >= 0 && uint64 (Contract.Result<int>()) + digits = 28UL)
    if digits > 28UL then -1 else 28 - int digits

// The printed decimal scale uses the low five bits of the high word.
[<Pure>]
let PackedPower high =
    Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= 28)
    Contract.Ensures(uint32 (Contract.Result<int>()) = (if high % 32u < 28u then high % 32u else 28u))
    Math.Min(28, int (high &&& 31u))

[<Pure>]
let DecimalDivisor (name: string) =
    Contract.Requires(name <> null)
    Contract.Ensures(Contract.Result<bool>() =
        (name = "Divide" || name = "Remainder" || name = "op_Division" || name = "op_Modulus"))
    match name with
    | "op_Division" | "Divide" | "op_Modulus" | "Remainder" -> true
    | _ -> false

// Only homogeneous fields of one, two, four or eight bytes have a known stride.
[<Pure>]
let PackedArray sequential declaredSize isInline bits mixedWidths =
    Contract.Ensures(Contract.Result<bool>() =
        (sequential && declaredSize = 0 && not isInline && not mixedWidths &&
         bits >= 8 && bits <= 64 && (bits &&& (bits - 1)) = 0))
    match bits with
    | 8 | 16 | 32 | 64 -> sequential && declaredSize = 0 && not isInline && not mixedWidths
    | _ -> false

[<Pure>]
let StoreWidth (valueBits: int) bytes =
    Contract.Requires(bytes >= 0 && bytes <= Int32.MaxValue / 8)
    Contract.Ensures(Contract.Result<int>() >= valueBits && int64 (Contract.Result<int>()) >= int64 bytes * 8L)
    Contract.Ensures(Contract.Result<int>() = valueBits || int64 (Contract.Result<int>()) = int64 bytes * 8L)
    Math.Max(valueBits, 8 * bytes)
