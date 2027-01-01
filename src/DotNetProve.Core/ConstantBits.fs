namespace global

type ZeroFold =
    | None = 0
    | Zero = 1
    | Left = 2
    | Right = 3

namespace DotNetProve.Core

open System
open System.Diagnostics.Contracts
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// Concrete bit-vector operations in the SMT constant folder. Wider
// vectors stay symbolic, but Mask also handles their low word.
module ConstantBits =
#if SELF_PROOF
    // Independent reference implementations on the production domains.
    [<Pure; NoCompilerInlining>]
    let internal ReferenceMask w =
        if w = 0 then 0UL
        elif w >= 64 then UInt64.MaxValue
        else UInt64.MaxValue >>> (64 - w)

    [<Pure>]
    let internal ReferenceSignExtend k w =
        let mask = ReferenceMask w
        let sign = 1UL <<< (w - 1)
        if k &&& sign = 0UL then int64 (k &&& mask) else int64 (k ||| ~~~mask)

    [<Pure>]
    let internal ReferenceCanFold x y w =
        let mask = ReferenceMask w
        let divisor = y &&& mask
        divisor <> 0UL && (divisor <> mask || (x &&& mask) <> (1UL <<< (w - 1)))

    [<SelfProof.NoOverflow; SelfProof.NoThrow; SelfProof.Deterministic; SelfProof.EquivalentTo(nameof ReferenceMask)>]
#endif
    [<Pure; NoCompilerInlining>]
    let Mask w =
        Contract.Requires(w >= 0)
        Contract.Ensures(
            if w = 0 then Contract.Result<uint64>() = 0UL
            elif w >= 64 then Contract.Result<uint64>() = UInt64.MaxValue
            else Contract.Result<uint64>() = WordShifts.Right UInt64.MaxValue (64 - w))
        if w >= 64 then UInt64.MaxValue else WordShifts.Left 1UL w - 1UL

#if SELF_PROOF
    [<SelfProof.NoOverflow; SelfProof.NoThrow; SelfProof.Deterministic; SelfProof.EquivalentTo(nameof ReferenceSignExtend)>]
#endif
    [<Pure; NoCompilerInlining>]
    let SignExtend (k: uint64) w =
        Contract.Requires(w >= 1 && w <= 64)
        Contract.Ensures(Contract.Result<int64>() =
            WordShifts.Arithmetic (int64 (WordShifts.Left k (64 - w))) (64 - w))
        Contract.Ensures(uint64 (Contract.Result<int64>()) &&& Mask w = (k &&& Mask w))
        Contract.Ensures(uint64 (Contract.Result<int64>()) &&& ~~~(Mask w) =
            (if k &&& (WordShifts.Left 1UL (w - 1)) = 0UL then 0UL else ~~~(Mask w)))
        if w >= 64 then int64 k else int64 (k <<< (64 - w)) >>> (64 - w)

    // Preserve all shared low bits, replicate only the source sign bit
    // and clear bits above the result.
    [<Pure; NoCompilerInlining>]
    let ResizeWord value source target signed =
        Contract.Requires(source >= 1 && source <= 64)
        Contract.Requires(target >= 1 && target <= 64)
        Contract.Ensures(Contract.Result<uint64>() &&& ~~~(Mask target) = 0UL)
        Contract.Ensures(Contract.Result<uint64>() &&& Mask source = (value &&& Mask source &&& Mask target))
        Contract.Ensures(Contract.Result<uint64>() &&& ~~~(Mask source) =
            (if signed && value &&& (WordShifts.Left 1UL (source - 1)) <> 0UL then Mask target &&& ~~~(Mask source) else 0UL))
        let extended = if signed then uint64 (SignExtend value source) else value &&& Mask source
        extended &&& Mask target

    // Both signed division and remainder can throw on zero or MinValue / -1.
#if SELF_PROOF
    [<SelfProof.NoOverflow; SelfProof.NoThrow; SelfProof.Deterministic; SelfProof.EquivalentTo(nameof ReferenceCanFold)>]
#endif
    [<Pure; NoCompilerInlining>]
    let CanFoldSignedDivision x y w =
        Contract.Requires(w >= 1 && w <= 64)
        Contract.Ensures(Contract.Result<bool>() =
            (y &&& Mask w <> 0UL && not (x &&& Mask w = (WordShifts.Left 1UL (w - 1)) && y &&& Mask w = Mask w)))
        let divisor = SignExtend y w
        divisor <> 0L && not (divisor = -1L && SignExtend x w = SignExtend (1UL <<< (w - 1)) w)

    // A shift by the width or more leaves just copies of the sign bit.
    [<Pure>]
    let ArithmeticShiftRight (x: uint64) (count: uint64) w =
        Contract.Requires(w >= 1 && w <= 64)
        Contract.Ensures(count >= uint64 w ||
            Contract.Result<int64>() = SignExtend (WordShifts.Right x (int count)) (w - int count))
        Contract.Ensures(count < uint64 w ||
            Contract.Result<int64>() = (if x &&& (WordShifts.Left 1UL (w - 1)) = 0UL then 0L else -1L))
        WordShifts.Arithmetic (SignExtend x w) (int (Math.Min(count, uint64 w - 1UL)))

    // CLR shifts mask their counts. SMT logical shifts by the width or
    // more yield zero. Specify the retained and discarded bits separately.
    [<Pure>]
    let ShiftLeft (word: uint64) (count: uint64) w =
        Contract.Requires(w >= 1 && w <= 64)
        Contract.Ensures(Contract.Result<uint64>() &&& ~~~(Mask w) = 0UL)
        Contract.Ensures(
            if count >= uint64 w then Contract.Result<uint64>() = 0UL
            else Contract.Result<uint64>() &&& Mask (int count) = 0UL &&
                 WordShifts.Right (Contract.Result<uint64>()) (int count) = (word &&& Mask (w - int count)))
        if count >= uint64 w then 0UL else (word <<< int count) &&& Mask w

    [<Pure>]
    let LogicalShiftRight (word: uint64) (count: uint64) w =
        Contract.Requires(w >= 1 && w <= 64)
        Contract.Ensures(
            if count >= uint64 w then Contract.Result<uint64>() = 0UL
            else Contract.Result<uint64>() &&& ~~~(Mask (w - int count)) = 0UL &&
                 WordShifts.Left (Contract.Result<uint64>()) (int count) = (word &&& Mask w &&& ~~~(Mask (int count))))
        if count >= uint64 w then 0UL else WordShifts.Right (word &&& Mask w) (int count)

    // Flipping the sign bit converts signed order into unsigned order.
    [<Pure; NoCompilerInlining>]
    let SignedOrder x y w =
        Contract.Requires(w >= 1 && w <= 64)
        Contract.Ensures((Contract.Result<int>() = 0) = ((x &&& Mask w) = (y &&& Mask w)))
        Contract.Ensures((Contract.Result<int>() < 0) =
            (((x &&& Mask w) ^^^ (WordShifts.Left 1UL (w - 1))) < ((y &&& Mask w) ^^^ (WordShifts.Left 1UL (w - 1)))))
        let a, b = SignExtend x w, SignExtend y w
        if a < b then -1 elif a > b then 1 else 0

    // Zero on the left does not cancel subtraction.
    [<Pure>]
    let FoldZero (op: string) leftZero rightZero =
        Contract.Requires(op <> null)
        Contract.Ensures((Contract.Result<ZeroFold>() = ZeroFold.Zero) =
            ((leftZero || rightZero) && (op = "bvand" || op = "bvmul")))
        Contract.Ensures((Contract.Result<ZeroFold>() = ZeroFold.Left) =
            (rightZero && (op = "bvadd" || op = "bvor" || op = "bvxor")))
        Contract.Ensures((Contract.Result<ZeroFold>() = ZeroFold.Right) =
            (not rightZero && leftZero && (op = "bvadd" || op = "bvor" || op = "bvxor")))
        Contract.Ensures(uint32 (Contract.Result<ZeroFold>()) <= 3u)
        match op with
        | _ when not leftZero && not rightZero -> ZeroFold.None
        | "bvand" | "bvmul" -> ZeroFold.Zero
        | "bvadd" | "bvor" | "bvxor" -> if rightZero then ZeroFold.Left else ZeroFold.Right
        | _ -> ZeroFold.None
