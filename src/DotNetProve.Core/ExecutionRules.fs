module DotNetProve.Core.ExecutionRules

open System
open System.Diagnostics.Contracts
open type System.Reflection.Metadata.ILOpCode
open DotNetProve.Core.IlRules
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// Only inspect existing stack entries consumed by this call.
[<Pure>]
let CallWindow parameters hasThis op depth =
    Contract.Requires(parameters >= 0 && parameters < Int32.MaxValue)
    Contract.Requires(depth >= 0)
    Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= depth)
    Contract.Ensures(Contract.Result<int>() =
        (if depth <= parameters then depth elif hasThis && op <> 0x73 then parameters + 1 else parameters))
    min (CallPops parameters hasThis op) depth

[<Pure>]
let ReceiverIndex depth needs =
    Contract.Requires(depth >= 0)
    Contract.Ensures((Contract.Result<int>() = -1) = (needs < 0 || needs >= depth))
    Contract.Ensures(Contract.Result<int>() = -1 ||
        Contract.Result<int>() >= 0 && Contract.Result<int>() < depth &&
        int64 (Contract.Result<int>()) + 1L + int64 needs = int64 depth)
    if needs >= 0 && needs < depth then depth - 1 - needs else -1

[<Pure>]
let ParameterIndex p instance (available: int) =
    Contract.Requires(p >= 0 && int64 p + (if instance then 1L else 0L) < int64 available)
    Contract.Ensures(Contract.Result<int>() >= p && Contract.Result<int>() - p = (if instance then 1 else 0))
    Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() < available)
    if instance then p + 1 else p

[<Pure>]
let ObserveConstant count root discovery entry bits =
    Contract.Ensures(not (Contract.Result<bool>()) =
        (count >= 10 || not root && (not discovery || not entry) || bits <> 32 && bits <> 64))
    match bits with
    | 32 | 64 -> count < 10 && (root || discovery && entry)
    | _ -> false

[<Pure; NoCompilerInlining>]
let CanWrap (op: string) =
    Contract.Requires(not (isNull op))
    Contract.Ensures(Contract.Result<bool>() = (op = "bvmul" || op = "bvsub" || op = "bvadd"))
    match op with
    | "bvadd" | "bvsub" | "bvmul" -> true
    | _ -> false

[<Pure>]
let TraceArithmetic (op: string) =
    Contract.Requires(not (isNull op))
    Contract.Ensures(Contract.Result<bool>() =
        (op = "bvadd" || op = "bvsub" || op = "bvmul" ||
         op = "bvsdiv" || op = "bvudiv" || op = "bvsrem" || op = "bvurem"))
    match op with
    | "bvsdiv" | "bvudiv" | "bvsrem" | "bvurem" -> true
    | _ -> CanWrap op

[<Pure>]
let TraceComparison constant (op: string) =
    Contract.Requires(not (isNull op))
    Contract.Ensures(Contract.Result<bool>() =
        (not constant && (op = "=" || op = "bvult" || op = "bvugt" || op = "bvslt" || op = "bvsgt")))
    match op with
    | "bvsgt" | "bvslt" | "bvugt" | "bvult" | "=" -> not constant
    | _ -> false

// Reject unknown operators before a specialized comparison picks a default relation.
[<Pure; NoCompilerInlining>]
let ComparisonKind (op: string) =
    Contract.Ensures((Contract.Result<int>() = 1) =
        (op = "=" || op = "bvugt" || op = "bvult" || op = "bvuge" || op = "bvule"))
    Contract.Ensures((Contract.Result<int>() = 2) =
        (op = "bvsgt" || op = "bvslt" || op = "bvsge" || op = "bvsle"))
    Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= 2)
    match op with
    | "bvsgt" | "bvslt" | "bvsge" | "bvsle" -> 2
    | "=" | "bvugt" | "bvult" | "bvuge" | "bvule" -> 1
    | _ -> 0

[<Pure>]
let NullReference literal marked emptyRegion knownNull =
    Contract.Ensures(not (Contract.Result<bool>()) =
        (not literal && (not marked || not emptyRegion || not knownNull)))
    literal || marked && emptyRegion && knownNull

[<Pure>]
let ScalarComparison spanA spanB refA refB mixedA mixedB =
    Contract.Ensures(not (Contract.Result<bool>()) = (spanA || refA || mixedA || spanB || refB || mixedB))
    not spanA && not spanB && not refA && not refB && not mixedA && not mixedB

[<Pure>]
let ReferenceCollection strings list union table option items =
    Contract.Ensures(not (Contract.Result<bool>()) =
        (not strings && not list && not union && not table && not option && not items))
    strings || list || union || table || option || items

[<Pure>]
let CheckMeasure recursive hasMeasure quiet measured =
    Contract.Ensures(not (Contract.Result<bool>()) = (measured || quiet <> 0 || not hasMeasure || not recursive))
    recursive && hasMeasure && quiet = 0 && not measured

[<Pure>]
let UnsignedFloatWidth next =
    Contract.Ensures(Contract.Result<int>() = (if next = 0x6b then 32 else 64))
    if next = int Conv_r4 then 32 else 64

[<Pure; NoCompilerInlining>]
let TruthBranch op =
    Contract.Ensures(Contract.Result<bool>() = (op = 0x2c || op = 0x2d || op = 0x39 || op = 0x3a))
    match op with
    | Opcode Brtrue | Opcode Brtrue_s | Opcode Brfalse | Opcode Brfalse_s -> true
    | _ -> false

// Native conversion keeps the region and offset. No absolute address is available.
[<Pure>]
let KeepStackAddress op currentFrame logical atBase =
    Contract.Ensures(Contract.Result<bool>() =
        ((op = 0xd3 || op = 0xe0) && atBase && currentFrame && not logical))
    match op with
    | Opcode Conv_u | Opcode Conv_i -> currentFrame && not logical && atBase
    | _ -> false
