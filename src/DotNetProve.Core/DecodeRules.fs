module DotNetProve.Core.DecodeRules

open System
open System.Diagnostics.Contracts
open type System.Reflection.Metadata.ILOpCode
open DotNetProve.Core.IlRules
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

#if CONTRACTS_FULL
// Independent reference for the fixed-width decoder. Group the numeric
// encodings here and match the named opcodes in the production body.
[<Pure; NoCompilerInlining>]
let internal EncodedSize op =
    match op with
    | 0x1f | 0xde | 0xfe12 -> 1
    | 0x21 | 0x23 -> 8
    | 0x20 | 0x22 | 0x79 | 0x8c | 0x8d | 0x8f | 0xc2 | 0xc6 | 0xd0 | 0xdd
    | 0xfe06 | 0xfe07 | 0xfe15 | 0xfe16 | 0xfe1c -> 4
    | _ when op >= 0x0e && op <= 0x13 || op >= 0x2b && op <= 0x37 -> 1
    | _ when op >= 0xfe09 && op <= 0xfe0e -> 2
    | _ when op >= 0x27 && op <= 0x29 || op >= 0x38 && op <= 0x44 || op >= 0x6f && op <= 0x75 ||
             op >= 0x7b && op <= 0x81 || op >= 0xa3 && op <= 0xa5 -> 4
    | _ -> 0
#endif

[<Pure; NoCompilerInlining>]
let FixedOperandSize opcode =
    Contract.Requires(opcode >= 0 && opcode <= 65535 && opcode <> 0x45)
#if CONTRACTS_FULL
    Contract.Ensures(Contract.Result<int>() = EncodedSize opcode)
#endif
    match opcode with
    | Between Br_s Blt_un_s | Opcode Leave_s -> 1
    | Between Br Blt_un | Opcode Leave -> 4
    | Opcode Ldarg_s | Opcode Starg_s | Opcode Ldloc_s | Opcode Stloc_s
    | Opcode Ldc_i4_s | Opcode Ldarga_s | Opcode Ldloca_s | Opcode Unaligned -> 1
    | Opcode Ldarg | Opcode Starg | Opcode Ldloc | Opcode Stloc | Opcode Ldarga | Opcode Ldloca -> 2
    | Opcode Ldc_i8 | Opcode Ldc_r8 -> 8
    | Opcode Ldc_i4 | Opcode Ldc_r4 | Opcode Jmp | Opcode Call | Opcode Calli | Opcode Callvirt
    | Opcode Cpobj | Opcode Ldobj | Opcode Ldstr | Opcode Newobj | Opcode Castclass
    | Opcode Isinst | Opcode Unbox | Opcode Ldfld | Opcode Ldflda | Opcode Stfld
    | Opcode Ldsfld | Opcode Ldsflda | Opcode Stsfld | Opcode Stobj | Opcode Box
    | Opcode Newarr | Opcode Ldelema | Opcode Ldelem | Opcode Stelem | Opcode Unbox_any
    | Opcode Refanyval | Opcode Mkrefany | Opcode Ldtoken | Opcode Ldftn
    | Opcode Ldvirtftn | Opcode Initobj | Opcode Constrained | Opcode Sizeof -> 4
    | _ -> 0

[<Pure; NoCompilerInlining>]
let LocalOperandSize op =
    Contract.Requires(op >= 0 && op <= 65535)
    Contract.Ensures(Contract.Result<int>() =
        (if op >= 6 && op <= 13 then 0
         elif op >= 17 && op <= 19 then 1
         elif op >= 0xfe0c && op <= 0xfe0e then 2
         else -1))
    if IlOperands.LocalIndex op 0 < 0 then -1 else FixedOperandSize op

[<Pure; NoCompilerInlining>]
let FixedEnd start op length =
    Contract.Requires(op >= 0 && op <= 65535 && op <> 0x45)
    Contract.Requires(length >= 0)
    Contract.Ensures(
        if start < 0 then Contract.Result<int>() = -1
        elif op >= 256 then
            int64 (Contract.Result<int>()) =
                (if int64 start + 2L + int64 (FixedOperandSize op) > int64 length then -1L
                 else int64 start + 2L + int64 (FixedOperandSize op))
        else
            int64 (Contract.Result<int>()) =
                (if int64 start + 1L + int64 (FixedOperandSize op) > int64 length then -1L
                 else int64 start + 1L + int64 (FixedOperandSize op)))
    Contract.Ensures(Contract.Result<int>() = -1 || Contract.Result<int>() > start && Contract.Result<int>() <= length)
    IlOperands.InstructionEnd start (if op > 255 then 2 else 1) (FixedOperandSize op) length
