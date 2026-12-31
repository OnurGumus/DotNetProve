namespace global

type BooleanFold = Symbolic = 0 | Left = 1 | Right = 2 | Constant = 3
type PointerOp = Unsupported = 0 | AddLeft = 1 | AddRight = 2 | Subtract = 3 | Distance = 4
type Narrowing = Identity = 0 | Resize = 1 | TruncateFirst = 2

[<System.Flags>]
type IntegerView = Unknown = 0 | Signed = 1 | Unsigned = 2 | Both = 3

namespace DotNetProve.Core

open System.Diagnostics.Contracts
open DotNetProve.Core.EvidenceRules
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

module SymbolicRules =
    // A symbolic operand has neither a known true nor a known false value.
    [<Pure; NoCompilerInlining>]
    let FoldAnd leftFalse rightFalse leftTrue rightTrue =
        Contract.Requires(not (leftFalse && leftTrue) && not (rightFalse && rightTrue))
        Contract.Ensures((Contract.Result<BooleanFold>() = BooleanFold.Constant) = (leftFalse || rightFalse))
        Contract.Ensures((Contract.Result<BooleanFold>() = BooleanFold.Right) = (leftTrue && not rightFalse))
        Contract.Ensures((Contract.Result<BooleanFold>() = BooleanFold.Left) = (rightTrue && not leftFalse && not leftTrue))
        Contract.Ensures((Contract.Result<BooleanFold>() = BooleanFold.Symbolic) =
            not (leftFalse || rightFalse || leftTrue || rightTrue))
        match leftFalse || rightFalse, leftTrue, rightTrue with
        | true, _, _ -> BooleanFold.Constant
        | _, true, _ -> BooleanFold.Right
        | _, _, true -> BooleanFold.Left
        | _ -> BooleanFold.Symbolic

    [<Pure>]
    let FoldOr leftFalse rightFalse leftTrue rightTrue =
        Contract.Requires(not (leftFalse && leftTrue) && not (rightFalse && rightTrue))
        Contract.Ensures((Contract.Result<BooleanFold>() = BooleanFold.Constant) = (leftTrue || rightTrue))
        Contract.Ensures((Contract.Result<BooleanFold>() = BooleanFold.Right) = (leftFalse && not rightTrue))
        Contract.Ensures((Contract.Result<BooleanFold>() = BooleanFold.Left) = (rightFalse && not leftTrue && not leftFalse))
        Contract.Ensures((Contract.Result<BooleanFold>() = BooleanFold.Symbolic) =
            not (leftFalse || rightFalse || leftTrue || rightTrue))
        FoldAnd leftTrue rightTrue leftFalse rightFalse

    [<Pure>]
    let CanResizeWord source target =
        Contract.Ensures(not (Contract.Result<bool>()) = (source <= 0 || source > 64 || target <= 0 || target > 64))
        match source, target with
        | PositiveUpTo 64, PositiveUpTo 64 -> true
        | _ -> false

    [<Pure>]
    let NarrowPlan (source: int) bits stack =
        Contract.Ensures((Contract.Result<Narrowing>() = Narrowing.Identity) = (source = stack && source <= bits))
        Contract.Ensures((Contract.Result<Narrowing>() = Narrowing.Resize) = (source <> stack && source <= bits))
        Contract.Ensures((Contract.Result<Narrowing>() = Narrowing.TruncateFirst) = (bits < source))
        if bits < source then Narrowing.TruncateFirst
        elif source = stack then Narrowing.Identity
        else Narrowing.Resize

    // A join preserves every signed and unsigned interpretation of the value.
    [<Pure>]
    let JoinViews (left: IntegerView) (right: IntegerView) =
        Contract.Requires(uint32 left <= 3u && uint32 right <= 3u)
        Contract.Ensures(uint32 (Contract.Result<IntegerView>()) <= 3u)
        Contract.Ensures((Contract.Result<IntegerView>() &&& IntegerView.Signed <> IntegerView.Unknown) =
            (left &&& IntegerView.Signed <> IntegerView.Unknown || right &&& IntegerView.Signed <> IntegerView.Unknown))
        Contract.Ensures((Contract.Result<IntegerView>() &&& IntegerView.Unsigned <> IntegerView.Unknown) =
            (left &&& IntegerView.Unsigned <> IntegerView.Unknown || right &&& IntegerView.Unsigned <> IntegerView.Unknown))
        left ||| right

    [<Pure>]
    let JoinStringIds enabled hasId leftBytes rightBytes sameMemory =
        Contract.Ensures(not (Contract.Result<bool>()) =
            (not enabled || sameMemory || (not hasId && (leftBytes <> 2 || rightBytes <> 2))))
        enabled && (hasId || (leftBytes = 2 && rightBytes = 2)) && not sameMemory

    [<Pure>]
    let JoinObjectIds objectA objectB refA refB sameMemory =
        Contract.Ensures(not (Contract.Result<bool>()) =
            (not objectA && not objectB && (not refA || not refB || sameMemory)))
        objectA || objectB || (refA && refB && not sameMemory)

    [<Pure>]
    let ReuseScalar sameTerm span reference heldA heldB =
        Contract.Ensures(not (Contract.Result<bool>()) = (not sameTerm || span || reference || heldA || heldB))
        sameTerm && not span && not reference && not heldA && not heldB

    [<Pure>]
    let CompareById objectA objectB refA refB arrayA arrayB =
        Contract.Ensures(Contract.Result<bool>() =
            ((objectA && not refA) || (objectB && not refB) || (arrayA && arrayB) || (arrayA && refB) || (arrayB && refA)))
        (objectA && not refA) || (objectB && not refB) || (arrayA && (arrayB || refB)) || (arrayB && refA)

    [<Pure>]
    let ComparableLocations (regionA: int) regionB objectA objectB =
        Contract.Ensures(not (Contract.Result<bool>()) = (regionA <> regionB && (not objectA || not objectB)))
        regionA = regionB || (objectA && objectB)

    [<Pure>]
    let LogicalOrdering equality sameRegion logical nullA nullB =
        Contract.Ensures(not (Contract.Result<bool>()) = (equality || not sameRegion || not logical || nullA || nullB))
        not equality && sameRegion && logical && not (nullA || nullB)

    // Pointer differences require both references to belong to one region.
    [<Pure>]
    let PointerArithmetic (op: string) refA refB widthA widthB sameMemory =
        Contract.Requires(not (isNull op))
        Contract.Requires(not refA || widthA = 0)
        Contract.Requires(not refB || widthB = 0)
        Contract.Ensures((Contract.Result<PointerOp>() = PointerOp.AddLeft) = (op = "bvadd" && refA && widthB > 0))
        Contract.Ensures((Contract.Result<PointerOp>() = PointerOp.AddRight) = (op = "bvadd" && refB && widthA > 0))
        Contract.Ensures((Contract.Result<PointerOp>() = PointerOp.Subtract) = (op = "bvsub" && refA && widthB > 0))
        Contract.Ensures((Contract.Result<PointerOp>() = PointerOp.Distance) = (op = "bvsub" && refA && refB && sameMemory))
        Contract.Ensures(uint32 (Contract.Result<PointerOp>()) <= 4u)
        match op, refA, refB with
        | "bvadd", true, _ when widthB > 0 -> PointerOp.AddLeft
        | "bvadd", _, true when widthA > 0 -> PointerOp.AddRight
        | "bvsub", true, _ when widthB > 0 -> PointerOp.Subtract
        | "bvsub", true, true when sameMemory -> PointerOp.Distance
        | _ -> PointerOp.Unsupported

    [<Pure>]
    let CheckTruncation overflowChecks floating (bits: int) source =
        Contract.Ensures(not (Contract.Result<bool>()) = (not overflowChecks || floating || bits >= source))
        overflowChecks && not floating && bits < source
