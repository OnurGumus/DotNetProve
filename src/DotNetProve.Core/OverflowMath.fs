module DotNetProve.Core.OverflowMath

open System.Diagnostics.Contracts
open type IntegerView
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// Missing type information cannot cancel a known view. With no evidence,
// both the signed and unsigned interpretations have to fit.
#if SELF_PROOF
[<SelfProof.NoOverflow>]
#endif
[<Pure; NoCompilerInlining>]
let Views (left: IntegerView) (right: IntegerView) (destination: IntegerView) =
    Contract.Requires(uint32 left <= 3u && uint32 right <= 3u && uint32 destination <= 3u)
    Contract.Ensures(uint32 (Contract.Result<IntegerView>()) <= 3u)
    Contract.Ensures(((Contract.Result<IntegerView>() &&& Signed) <> Unknown) =
        (left = Unknown && right = Unknown && destination = Unknown ||
         (left &&& Signed) <> Unknown || (right &&& Signed) <> Unknown || (destination &&& Signed) <> Unknown))
    Contract.Ensures(((Contract.Result<IntegerView>() &&& Unsigned) <> Unknown) =
        (left = Unknown && right = Unknown && destination = Unknown ||
         (left &&& Unsigned) <> Unknown || (right &&& Unsigned) <> Unknown || (destination &&& Unsigned) <> Unknown))
    match left ||| right ||| destination with
    | IntegerView.Unknown -> Both
    | views -> views

// Addition and subtraction need one carry or sign bit. A product may need
// every bit of both operands, independent of the host word size.
#if SELF_PROOF
[<SelfProof.NoOverflow; SelfProof.Deterministic>]
#endif
[<Pure; NoCompilerInlining>]
let ArithmeticBits width multiply =
    Contract.Requires(width >= 1 && width <= 64)
    Contract.Ensures(Contract.Result<int>() > width && Contract.Result<int>() <= 128)
    Contract.Ensures(if multiply then Contract.Result<int>() - width = width else Contract.Result<int>() - width = 1)
    if multiply then 2 * width else width + 1

[<Pure>]
let ExactArithmeticWidth bits =
    Contract.Requires(bits >= 1 && bits <= 64)
    Contract.Ensures(Contract.Result<int>() - bits = bits && Contract.Result<int>() <= 128)
    ArithmeticBits bits true

#if SELF_PROOF
[<SelfProof.NoOverflow; SelfProof.Deterministic>]
#endif
[<Pure>]
let ComparisonBits source target =
    Contract.Requires(source >= 1 && source <= 64 && target >= 1 && target <= 64)
    Contract.Ensures(Contract.Result<int>() > source && Contract.Result<int>() > target)
    Contract.Ensures(Contract.Result<int>() <= 65)
    Contract.Ensures(Contract.Result<int>() - 1 = source || Contract.Result<int>() - 1 = target)
    (if source > target then source else target) + 1

// Unsigned bytes and shorts load as nonnegative Int32s.
[<Pure>]
let StackView (bits: int) stackWidth signed =
    Contract.Ensures((Contract.Result<IntegerView>() = Unsigned) = (not signed && bits >= stackWidth))
    Contract.Ensures(Contract.Result<IntegerView>() = Unsigned || Contract.Result<IntegerView>() = Signed)
    if bits < stackWidth || signed then Signed else Unsigned

// A literal supplies no evidence of signedness. Negation always checks
// a signed value, even for constant operands.
[<Pure>]
let ArithmeticViews negate (a: IntegerView) constantA (b: IntegerView) constantB (destination: IntegerView) =
    Contract.Requires(uint32 a <= 3u && uint32 b <= 3u && uint32 destination <= 3u)
    Contract.Ensures(Contract.Result<IntegerView>() <> Unknown)
    Contract.Ensures(
        if negate then Contract.Result<IntegerView>() = Signed
        elif (constantA || a = Unknown) && (constantB || b = Unknown) && destination = Unknown then
            Contract.Result<IntegerView>() = Both
        elif constantA && constantB then Contract.Result<IntegerView>() = destination
        elif constantA then Contract.Result<IntegerView>() = (b ||| destination)
        elif constantB then Contract.Result<IntegerView>() = (a ||| destination)
        else Contract.Result<IntegerView>() = (a ||| b ||| destination))
    if negate then Signed
    else Views (if constantA then Unknown else a) (if constantB then Unknown else b) destination

// A narrow store loses bits. Only a full-width scalar destination can
// supply signedness evidence for the arithmetic itself.
[<Pure>]
let StoreView scalar bits signed =
    Contract.Ensures((Contract.Result<IntegerView>() = Unknown) = (not scalar || bits < 32))
    Contract.Ensures((Contract.Result<IntegerView>() = Signed) = (scalar && bits >= 32 && signed))
    Contract.Ensures((Contract.Result<IntegerView>() = Unsigned) = (scalar && bits >= 32 && not signed))
    if not scalar || bits < 32 then Unknown
    elif signed then Signed
    else Unsigned
