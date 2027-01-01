module DotNetProve.Core.TimeRules

open System.Diagnostics.Contracts
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

[<Literal>]
let DateOnlyType = "System.DateOnly"

[<Literal>]
let OffsetType = "System.DateTimeOffset"

// Names alone cannot establish assembly identity. The CLI still checks
// that the type definition belongs to the same module as System.Object.
[<Pure>]
let IsTimeType name =
    Contract.Ensures(Contract.Result<bool>() =
        (name = "System.TimeSpan" || name = "System.DateTime" ||
         name = "System.DateTimeOffset" || name = "System.DateOnly"))
    match name with
    | DateOnlyType | OffsetType | "System.DateTime" | "System.TimeSpan" -> true
    | _ -> false

// Inequality negates the equality test at the call site. Compare and
// CompareTo produce an integer, while operators produce a Boolean.
[<Pure>]
let Comparison (op: string) =
    Contract.Ensures(
        if op = "op_LessThan" then Contract.Result<string>() = "bvslt"
        elif op = "op_LessThanOrEqual" then Contract.Result<string>() = "bvsle"
        elif op = "op_GreaterThan" then Contract.Result<string>() = "bvsgt"
        elif op = "op_GreaterThanOrEqual" then Contract.Result<string>() = "bvsge"
        elif op = "Equals" || op = "op_Equality" || op = "op_Inequality" then Contract.Result<string>() = "="
        elif op = "Compare" || op = "CompareTo" then Contract.Result<string>() = "compare"
        else Contract.Result<string>() = "")
    match op with
    | "Compare" | "CompareTo" -> "compare"
    | "Equals" | "op_Equality" | "op_Inequality" -> "="
    | null -> ""
    | _ -> ScalarLayout.OrderOperator op
