module DotNetProve.Core.ConstantEvaluator

open System
open System.Diagnostics.Contracts
open DotNetProve.Core.ConstantBits
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// Unsupported or exceptional operations stay symbolic in the caller.
[<Pure; NoCompilerInlining>]
let Normalize (value: uint64) w =
    Contract.Requires(w >= 0)
    Contract.Ensures(
        if w >= 64 then Contract.Result<uint64>() = value
        elif w = 0 then Contract.Result<uint64>() = 0UL
        else Contract.Result<uint64>() = WordShifts.Right (WordShifts.Left value (64 - w)) (64 - w))
    value &&& Mask w

// The guard excludes both exceptional cases on sign-extended words.
#if SELF_PROOF
[<SelfProof.NoThrow>]
#endif
[<Pure; NoCompilerInlining>]
let SignedDivision (dividend: int64) (divisor: int64) remainder =
    Contract.Requires(divisor <> 0L && not (divisor = -1L && dividend = Int64.MinValue))
    Contract.Ensures(remainder || int64 (Contract.Result<uint64>()) = dividend / divisor)
    Contract.Ensures(not remainder || int64 (Contract.Result<uint64>()) = dividend % divisor)
    if remainder then uint64 (dividend % divisor) else uint64 (dividend / divisor)

[<Pure>]
let Shift (x: uint64) (count: uint64) w op =
    Contract.Requires(w >= 1 && w <= 64)
    Contract.Requires(op = "bvshl" || op = "bvlshr" || op = "bvashr")
    Contract.Ensures(count < uint64 w || Contract.Result<uint64>() =
        (if op = "bvashr" && x &&& (WordShifts.Left 1UL (w - 1)) <> 0UL then UInt64.MaxValue else 0UL))
    Contract.Ensures(count >= uint64 w ||
        (if op = "bvshl" then Contract.Result<uint64>() = (WordShifts.Left x (int count) &&& Mask w)
         elif op = "bvlshr" then Contract.Result<uint64>() = WordShifts.Right (x &&& Mask w) (int count)
         else Contract.Result<uint64>() = uint64 (WordShifts.Arithmetic (SignExtend x w) (int count))))
    match op with
    | "bvshl" -> ShiftLeft x count w
    | "bvlshr" -> LogicalShiftRight x count w
    | _ -> uint64 (ArithmeticShiftRight x count w)

[<Pure; NoCompilerInlining>]
let UnsignedComparison op (x: uint64) (y: uint64) =
    Contract.Requires(op = "=" || op = "bvugt" || op = "bvult" || op = "bvuge" || op = "bvule")
    Contract.Ensures(Contract.Result<bool>() =
        (if op = "=" then x = y
         elif op = "bvult" then not (x >= y)
         elif op = "bvugt" then not (x <= y)
         elif op = "bvuge" then not (x < y)
         else not (x > y)))
    match op with
    | "bvugt" -> x > y
    | "bvult" -> x < y
    | "bvuge" -> x >= y
    | "bvule" -> x <= y
    | _ -> x = y

[<Pure; NoCompilerInlining>]
let SignedComparison op x y w =
    Contract.Requires(w >= 1 && w <= 64)
    Contract.Requires(op = "bvsgt" || op = "bvslt" || op = "bvsge" || op = "bvsle")
    Contract.Ensures(Contract.Result<bool>() =
        (if op = "bvsgt" then SignExtend x w > SignExtend y w
         elif op = "bvslt" then SignExtend x w < SignExtend y w
         elif op = "bvsge" then SignExtend x w >= SignExtend y w
         else SignExtend x w <= SignExtend y w))
    let order = SignedOrder x y w
    match op with
    | "bvsgt" -> order > 0
    | "bvslt" -> order < 0
    | "bvsge" -> order >= 0
    | _ -> order <= 0
