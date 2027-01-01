module DotNetProve.Core.WordOperations

open System.Diagnostics.Contracts
open DotNetProve.Core.ConstantBits
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// Fold in the low word. Const discards bits above the SMT width.
[<Pure>]
let AddOrSubtract (left: uint64) (right: uint64) subtract =
    Contract.Ensures(
        if subtract then Contract.Result<uint64>() + right = left
        else Contract.Result<uint64>() - right = left)
    if subtract then left - right else left + right

[<Pure>]
let Product (left: uint64) (right: uint64) =
    // Neither upper half affects the lower 32 bits.
    Contract.Ensures(uint32 (Contract.Result<uint64>()) = uint32 left * uint32 right)
    Contract.Ensures(Contract.Result<uint64>() = right * left)
    Contract.Ensures(left <> 1UL || Contract.Result<uint64>() = right)
    left * right

[<Pure>]
let Bitwise (left: uint64) (right: uint64) op =
    Contract.Requires(op = "bvand" || op = "bvor" || op = "bvxor")
    Contract.Ensures(Contract.Result<uint64>() =
        (if op = "bvand" then ~~~(~~~left ||| ~~~right)
         elif op = "bvor" then ~~~(~~~left &&& ~~~right)
         else (left ||| right) &&& ~~~(left &&& right)))
    match op with
    | "bvand" -> left &&& right
    | "bvor" -> left ||| right
    | _ -> left ^^^ right

#if SELF_PROOF
[<SelfProof.NoThrow>]
#endif
[<Pure>]
let UnsignedDivision (dividend: uint64) (divisor: uint64) remainder =
    Contract.Requires(divisor <> 0UL)
    Contract.Ensures(Contract.Result<uint64>() =
        (if remainder then dividend % divisor else dividend / divisor))
    Contract.Ensures(divisor <> 1UL || Contract.Result<uint64>() = (if remainder then 0UL else dividend))
    if remainder then dividend % divisor else dividend / divisor

// Interpret both words at the same width. For example, 0xff is -1 at width 8.
#if SELF_PROOF
[<SelfProof.NoThrow>]
#endif
[<Pure>]
let DivideWords x y width remainder =
    Contract.Requires(width >= 1 && width <= 64)
    Contract.Requires(CanFoldSignedDivision x y width)
    Contract.Ensures((x &&& Mask width) <> 0UL || Contract.Result<uint64>() = 0UL)
    let dividend = SignExtend x width
    let divisor = SignExtend y width
    let result = ConstantEvaluator.SignedDivision dividend divisor remainder
#if SELF_PROOF
    Contract.Assert(remainder || int64 result = dividend / divisor)
    Contract.Assert(not remainder || int64 result = dividend % divisor)
#endif
    result

[<Pure>]
let Compare op x y width =
    Contract.Requires(width >= 1 && width <= 64)
    Contract.Requires(ExecutionRules.ComparisonKind op <> 0)
    Contract.Ensures(Contract.Result<bool>() =
        (if op = "=" then x = y
         elif op = "bvugt" then x > y
         elif op = "bvult" then x < y
         elif op = "bvuge" then x >= y
         elif op = "bvule" then x <= y
         elif op = "bvsgt" then SignedOrder x y width > 0
         elif op = "bvslt" then SignedOrder x y width < 0
         elif op = "bvsge" then SignedOrder x y width >= 0
         else SignedOrder x y width <= 0))
    if ExecutionRules.ComparisonKind op = 1 then ConstantEvaluator.UnsignedComparison op x y
    else ConstantEvaluator.SignedComparison op x y width

// Pointer offsets wrap at the target width, independent of the host.
[<Pure>]
let WrapOffset (offset: uint64) width =
    Contract.Requires(width = 16 || width = 32 || width = 64)
    Contract.Ensures(
        if width = 64 then Contract.Result<uint64>() = offset
        elif width = 32 then Contract.Result<uint64>() = uint64 (uint32 offset)
        else Contract.Result<uint64>() = uint64 (uint16 offset))
    ConstantEvaluator.Normalize offset width
