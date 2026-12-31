module DotNetProve.Core.InstructionSemantics

open System.Diagnostics.Contracts
open System.Reflection.Metadata
open type System.Reflection.Metadata.ILOpCode
open DotNetProve.Core.IlRules
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// Check symbolic operators against the ECMA-335 encodings.
[<Pure>]
let BinaryOperator op =
    Contract.Requires(op >= 0x58 && op <= 0x61)
    Contract.Ensures(
        match op with
        | 0x58 -> Contract.Result<string>() = "bvadd"
        | 0x59 -> Contract.Result<string>() = "bvsub"
        | 0x5a -> Contract.Result<string>() = "bvmul"
        | 0x5b -> Contract.Result<string>() = "bvsdiv"
        | 0x5c -> Contract.Result<string>() = "bvudiv"
        | 0x5d -> Contract.Result<string>() = "bvsrem"
        | 0x5e -> Contract.Result<string>() = "bvurem"
        | 0x5f -> Contract.Result<string>() = "bvand"
        | 0x60 -> Contract.Result<string>() = "bvor"
        | _ -> Contract.Result<string>() = "bvxor")
    match LanguagePrimitives.EnumOfValue<uint16, ILOpCode> (uint16 op) with
    | ILOpCode.Add -> "bvadd"
    | ILOpCode.Sub -> "bvsub"
    | ILOpCode.Mul -> "bvmul"
    | ILOpCode.Div -> "bvsdiv"
    | ILOpCode.Div_un -> "bvudiv"
    | ILOpCode.Rem -> "bvsrem"
    | ILOpCode.Rem_un -> "bvurem"
    | ILOpCode.And -> "bvand"
    | ILOpCode.Or -> "bvor"
    | _ -> "bvxor"

// Both forms require a nonzero divisor. Signed operations also exclude
// the minimum value divided by -1.
[<Pure>]
let DivisionChecks op =
    Contract.Ensures(Contract.Result<int>() =
        (if op = 0x5b || op = 0x5d then 2 elif op = 0x5c || op = 0x5e then 1 else 0))
    match op with
    | Opcode Div | Opcode Rem -> 2
    | Opcode Div_un | Opcode Rem_un -> 1
    | _ -> 0

[<Pure>]
let ShiftOperator op =
    Contract.Requires(op >= 0x62 && op <= 0x64)
    Contract.Ensures(Contract.Result<string>() = (if op = 0x62 then "bvshl" elif op = 0x63 then "bvashr" else "bvlshr"))
    match op with
    | Opcode Shr -> "bvashr"
    | Opcode Shr_un -> "bvlshr"
    | _ -> "bvshl"

[<Pure>]
let CheckedSigned op =
    Contract.Requires(op >= 0xd6 && op <= 0xdb)
    Contract.Ensures(Contract.Result<bool>() = (op &&& 1 = 0))
    match op with
    | Opcode Add_ovf | Opcode Sub_ovf | Opcode Mul_ovf -> true
    | _ -> false

[<Pure>]
let CheckedOperator op =
    Contract.Requires(op >= 0xd6 && op <= 0xdb)
    Contract.Ensures(Contract.Result<string>() = (if op < 0xd8 then "add" elif op < 0xda then "mul" else "sub"))
    match op with
    | Opcode Add_ovf | Opcode Add_ovf_un -> "add"
    | Opcode Sub_ovf | Opcode Sub_ovf_un -> "sub"
    | _ -> "mul"

[<Pure>]
let ComparisonOperator op =
    Contract.Requires(op >= 0xfe01 && op <= 0xfe05)
    Contract.Ensures(Contract.Result<string>() =
        (if op = 0xfe01 then "=" elif op = 0xfe02 then "bvsgt" elif op = 0xfe03 then "bvugt"
         elif op = 0xfe04 then "bvslt" else "bvult"))
    match op with
    | Opcode Ceq -> "="
    | Opcode Cgt -> "bvsgt"
    | Opcode Clt -> "bvslt"
    | Opcode Cgt_un -> "bvugt"
    | _ -> "bvult"

[<Pure>]
let ShortBranch op =
    Contract.Ensures(Contract.Result<bool>() = (op >= 0x2b && op <= 0x37 || op = 0xde))
    match op with
    | Between Br_s Blt_un_s | Opcode Leave_s -> true
    | _ -> false

// The short and long forms share their comparison. Bne_un negates equality.
[<Pure; NoCompilerInlining>]
let BranchOperator op =
    Contract.Requires(op >= 0x2e && op <= 0x37 || op >= 0x3b && op <= 0x44)
    Contract.Ensures(
        match op with
        | 0x2f | 0x3c -> Contract.Result<string>() = "bvsge"
        | 0x30 | 0x3d -> Contract.Result<string>() = "bvsgt"
        | 0x31 | 0x3e -> Contract.Result<string>() = "bvsle"
        | 0x32 | 0x3f -> Contract.Result<string>() = "bvslt"
        | 0x34 | 0x41 -> Contract.Result<string>() = "bvuge"
        | 0x35 | 0x42 -> Contract.Result<string>() = "bvugt"
        | 0x36 | 0x43 -> Contract.Result<string>() = "bvule"
        | 0x37 | 0x44 -> Contract.Result<string>() = "bvult"
        | _ -> Contract.Result<string>() = "=")
    match LanguagePrimitives.EnumOfValue<uint16, ILOpCode> (uint16 op) with
    | ILOpCode.Bge_s | ILOpCode.Bge -> "bvsge"
    | ILOpCode.Bge_un_s | ILOpCode.Bge_un -> "bvuge"
    | ILOpCode.Bgt_s | ILOpCode.Bgt -> "bvsgt"
    | ILOpCode.Bgt_un_s | ILOpCode.Bgt_un -> "bvugt"
    | ILOpCode.Ble_s | ILOpCode.Ble -> "bvsle"
    | ILOpCode.Ble_un_s | ILOpCode.Ble_un -> "bvule"
    | ILOpCode.Blt_s | ILOpCode.Blt -> "bvslt"
    | ILOpCode.Blt_un_s | ILOpCode.Blt_un -> "bvult"
    | _ -> "="

[<Pure; NoCompilerInlining>]
let NegatesTest op =
    Contract.Ensures(Contract.Result<bool>() = (op = 0x2c || op = 0x39 || op = 0x33 || op = 0x40))
    match op with
    | Opcode Brfalse | Opcode Brfalse_s | Opcode Bne_un | Opcode Bne_un_s -> true
    | _ -> false
