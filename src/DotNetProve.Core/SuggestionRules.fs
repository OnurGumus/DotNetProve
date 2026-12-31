module DotNetProve.Core.SuggestionRules

open System.Diagnostics.Contracts
open DotNetProve.Core.EvidenceRules
open DotNetProve.Core.OutcomePolicy
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

[<Pure>]
let Eligible returns bounded aliases obligations =
    Contract.Ensures(not (Contract.Result<bool>()) =
        (returns <= 0 || returns > 24 || bounded || aliases <> 1 || obligations > 100))
    match returns with
    | PositiveUpTo 24 -> aliases = 1 && not bounded && obligations <= 100
    | _ -> false

[<Pure>]
let SimpleTheory quantifiers mixed values memories =
    Contract.Ensures(not (Contract.Result<bool>()) = (mixed || values <> 0 || memories <> 0 || quantifiers <> 0))
    quantifiers = 0 && not mixed && values = 0 && memories = 0

// Parameter names can shadow identifiers in the generated source.
[<Pure>]
let Reserved name fsharp =
    Contract.Ensures(Contract.Result<bool>() =
        (name = "Contract" || (fsharp && (name = "System" || name = "not" || name = "isNull" || name = "int64"))))
    match name with
    | "Contract" -> true
    | "System" | "not" | "isNull" | "int64" -> fsharp
    | _ -> false

[<Pure>]
let CanPost existing resultType =
    Contract.Ensures(not (Contract.Result<bool>()) =
        (existing || resultType = "Void" || resultType = "UInt32" || resultType = "UInt64"))
    match resultType with
    | "UInt32" | "UInt64" | "Void" -> false
    | _ -> not existing

[<Pure>]
let LengthThreshold (value: int64) =
    Contract.Ensures(not (Contract.Result<bool>()) = (value < 0L || value >= int64 System.Int32.MaxValue))
    uint64 value < uint64 System.Int32.MaxValue

[<Pure>]
let SignedConstant (value: int64) bits =
    Contract.Requires(bits = 32 || bits = 64)
    Contract.Ensures(Contract.Result<bool>() =
        (bits = 64 || (value >= int64 System.Int32.MinValue && value <= int64 System.Int32.MaxValue)))
    bits = 64 || int64 (int value) = value

[<Pure; NoCompilerInlining>]
let ArithmeticSymbol op =
    Contract.Ensures(Contract.Result<string>() =
        (if op = "bvadd" then "+" elif op = "bvsub" then "-" elif op = "bvmul" then "*"
         elif op = "bvsdiv" then "/" elif op = "bvsrem" then "%" else ""))
    match op with
    | "bvadd" -> "+"
    | "bvsub" -> "-"
    | "bvmul" -> "*"
    | "bvsdiv" -> "/"
    | "bvsrem" -> "%"
    | _ -> ""

// A pair of Int32 operands has an exact product in Int64.
[<Pure>]
let WideGuard constantLeft constantRight bits =
    Contract.Ensures(not (Contract.Result<bool>()) = (constantLeft || constantRight || bits <> 32))
    bits = 32 && not constantLeft && not constantRight

[<Pure>]
let GuardSet count minimized includeNull onlyNull =
    Contract.Ensures(not (Contract.Result<bool>()) =
        (count < 1 || count > 32 || (minimized && count > 4) || (onlyNull && not includeNull)))
    let limit = if minimized then 4 else 32
    match count with
    | PositiveUpTo limit -> includeNull || not onlyNull
    | _ -> false

// Require a legal execution and exclude every failing execution.
[<Pure>]
let ValidDomain (witness: string) (violation: string) =
    Contract.Requires(not (isNull witness) && not (isNull violation))
    Contract.Ensures(Contract.Result<bool>() = (witness = "sat" && violation = "unsat"))
    SolverRules.ParseAnswer witness = SolverAnswer.Sat &&
        SolverRules.ParseAnswer violation = SolverAnswer.Unsat

// The first two solver responses cover the proposed domain.
[<Pure>]
let PostIndex index count =
    Contract.Requires(count >= 0 && count <= System.Int32.MaxValue - 2)
    Contract.Requires(index >= 0 && index < count)
    Contract.Ensures(Contract.Result<int>() > 1 && int64 (Contract.Result<int>()) < 2L + int64 count &&
        Contract.Result<int>() - 2 = index)
    index + 2

[<Pure>]
let Verified result relies boundaries diagnostics =
    Contract.Ensures(not (Contract.Result<bool>()) =
        (result <> "proved" || relies <> 0 || boundaries <> 0 || diagnostics <> 0))
    match result with
    | ExactProof -> relies = 0 && boundaries = 0 && diagnostics = 0
    | _ -> false

[<Pure>]
let ExcludedCaller expectedFailure noEscape initializer =
    Contract.Ensures(not (Contract.Result<bool>()) = (not expectedFailure && not noEscape && not initializer))
    expectedFailure || noEscape || initializer

[<Pure>]
let SameSuggestion exists boundaries diagnostics conflict =
    Contract.Ensures(not (Contract.Result<bool>()) = (not exists || boundaries <> 0 || diagnostics <> 0 || conflict))
    exists && not conflict && diagnostics = 0 && boundaries = 0

[<Pure>]
let WithholdGuard existing dispatch indirect callers obligations =
    Contract.Ensures(not (Contract.Result<bool>()) =
        (not existing && not dispatch && not indirect && (callers <= 0 || not obligations)))
    existing || dispatch || indirect || (callers > 0 && obligations)

// A successful last width alone cannot establish the whole body.
[<Pure>]
let NeedsHints scope verified requested callerFailed blocked contract =
    Contract.Ensures(not (Contract.Result<bool>()) =
        (scope || (requested > 0 && verified = requested) || callerFailed || blocked || contract))
    not scope && (requested <= 0 || verified <> requested) && not callerFailed && not blocked && not contract

[<Pure>]
let ReportMethod blocked lines advice =
    Contract.Ensures(not (Contract.Result<bool>()) = (not blocked && lines = 0 && advice = 0))
    blocked || lines <> 0 || advice <> 0

[<Pure>]
let Change lines suggested =
    Contract.Ensures(not (Contract.Result<bool>()) = (lines <= 0 && not suggested))
    lines > 0 || suggested
