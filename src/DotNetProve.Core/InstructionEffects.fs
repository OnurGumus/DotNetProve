module DotNetProve.Core.InstructionEffects

open System.Diagnostics.Contracts
open type System.Reflection.Metadata.ILOpCode
open DotNetProve.Core.IlRules
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// Each analysis admits a different set of instructions. The contracts
// check the numeric encodings, including the two-byte forms.
// Calls and method-group creation inspected by the pointer analysis.
[<Pure>]
let ReferencesMethod op =
    Contract.Ensures(Contract.Result<bool>() =
        (op = 0x28 || op = 0x6f || op = 0xfe06 || op = 0x73))
    match op with
    | Opcode Call | Opcode Callvirt | Opcode Ldftn | Opcode Newobj -> true
    | _ -> false

[<Pure>]
let SlotAddress op =
    Contract.Ensures(Contract.Result<bool>() =
        (op = 0x0f || op = 0x12 || op = 0xfe0a || op = 0xfe0d))
    match op with
    | Opcode Ldarga_s | Opcode Ldarga | Opcode Ldloca_s | Opcode Ldloca -> true
    | _ -> false

[<Pure>]
let InteriorAddress op =
    Contract.Ensures(Contract.Result<bool>() =
        (op = 0x7c || op = 0x7f || op = 0x8f))
    match op with
    | Opcode Ldflda | Opcode Ldsflda | Opcode Ldelema -> true
    | _ -> false

// Taking the address permits an indirect write before OldValue is read.
[<Pure>]
let ChangesArgument op =
    Contract.Ensures(Contract.Result<bool>() =
        (op = 0x10 || op = 0xfe0b || op = 0x0f || op = 0xfe0a))
    match op with
    | Opcode Starg | Opcode Starg_s | Opcode Ldarga | Opcode Ldarga_s -> true
    | _ -> false

[<Pure>]
let DroppedOrThrown op =
    Contract.Ensures(Contract.Result<bool>() =
        (op = 0x7a || op = 0xfe1a || op = 0x26))
    match op with
    | Opcode Throw | Opcode Rethrow | Opcode Pop -> true
    | _ -> false

// An indirect jump or an indexed argument may use a custom comparer.
[<Pure>]
let MayUseComparer op =
    Contract.Ensures(Contract.Result<bool>() =
        (op = 0xfe09 || op = 0x0e || op = 0xfe0a || op = 0x0f || op = 0x27 || op = 0x29))
    match op with
    | Opcode Ldarg | Opcode Ldarg_s | Opcode Ldarga | Opcode Ldarga_s | Opcode Jmp | Opcode Calli -> true
    | _ -> false

[<Pure>]
let RecoversCapture op =
    Contract.Ensures(Contract.Result<bool>() =
        (op = 0x74 || op = 0x75 || op = 0xa5))
    match op with
    | Opcode Castclass | Opcode Isinst | Opcode Unbox_any -> true
    | _ -> false

[<Pure>]
let InstanceField op =
    Contract.Ensures(Contract.Result<bool>() =
        (op >= 0x7b && op <= 0x7d))
    match op with
    | Opcode Ldfld | Opcode Stfld | Opcode Ldflda -> true
    | _ -> false

[<Pure>]
let FinallyTransfer op =
    Contract.Ensures(Contract.Result<bool>() =
        (op >= 0xdc && op <= 0xde))
    match op with
    | Opcode Leave | Opcode Leave_s | Opcode Endfinally -> true
    | _ -> false

// Handled outside the expression that computes a new accumulator.
[<Pure>]
let FoldControl op =
    Contract.Ensures(Contract.Result<bool>() =
        (op = 0x45 || op = 0x2a || op = 0xfe0a || op = 0x0f))
    match op with
    | Opcode Switch | Opcode Ret | Opcode Ldarga | Opcode Ldarga_s -> true
    | _ -> false

[<Pure>]
let MethodPointer op =
    Contract.Ensures(Contract.Result<bool>() =
        (op = 0xfe06 || op = 0xfe07))
    match op with
    | Opcode Ldftn | Opcode Ldvirtftn -> true
    | _ -> false

[<Pure>]
let ReadsThroughPointer op =
    Contract.Ensures(Contract.Result<bool>() =
        (op >= 0x46 && op <= 0x50 || op = 0x71))
    match op with
    | Between Ldind_i1 Ldind_ref | Opcode Ldobj -> true
    | _ -> false

// A write in an entry or exit clause cannot be replayed as a pure assertion.
[<Pure>]
let ContractWrite op =
    Contract.Ensures(Contract.Result<bool>() =
        (op = 0x7d || op = 0x80 || op = 0x81 || op = 0xfe15 || op = 0x70 || op = 0xfe17 || op = 0xfe18 ||
         op = 0xfe0b || op = 0x10 || op >= 0x51 && op <= 0x57 || op = 0xdf || op >= 0x9b && op <= 0xa2 ||
         op = 0xa4))
    match op with
    | Opcode Stfld | Opcode Stsfld | Opcode Stobj | Opcode Initobj | Opcode Cpobj | Opcode Cpblk
    | Opcode Initblk | Opcode Starg | Opcode Starg_s | Between Stind_ref Stind_r8 | Opcode Stind_i
    | Between Stelem_i Stelem_ref | Opcode Stelem -> true
    | _ -> false

[<Pure>]
let CallSite op =
    Contract.Ensures(Contract.Result<bool>() =
        (op = 0x28 || op = 0x6f || op = 0x73))
    match op with
    | Opcode Call | Opcode Callvirt | Opcode Newobj -> true
    | _ -> false

// A field address can escape even if no stfld appears.
[<Pure>]
let FieldMutation op =
    Contract.Ensures(Contract.Result<bool>() =
        (op = 0x7d || op = 0x7c))
    match op with
    | Opcode Stfld | Opcode Ldflda -> true
    | _ -> false

// The operand of ldc.i4.s is read as a byte. Restore its sign here.
[<Pure>]
let IntegerLiteral op operand =
    Contract.Requires(op >= 0x15 && op <= 0x20)
    Contract.Requires(op <> 0x1f || operand >= 0 && operand <= 255)
    Contract.Ensures(Contract.Result<int>() =
        (if op < 0x1f then op - 22 elif op = 0x1f && operand >= 128 then operand - 256 else operand))
    match op with
    | Opcode Ldc_i4 -> operand
    | Opcode Ldc_i4_s -> int (sbyte operand)
    | _ -> SmallConstant op

[<Pure>]
let AsyncSetup op argument local =
    Contract.Ensures(not (Contract.Result<bool>()) =
        (argument < 0 && local < 0 && op <> 0x7c && op <> 0 && op <> 0x15 && op <> 0x2a))
    match op with
    | Opcode Ldflda | Opcode Nop | Opcode Ldc_i4_m1 | Opcode Ret -> true
    | _ -> argument >= 0 || local >= 0

[<Pure>]
let AwaitSpill op stores (local: int) saved argument =
    Contract.Ensures(not (Contract.Result<bool>()) =
        ((not stores || local = saved) && argument <> 0 && op <> 0x25 && op <> 0 && (op < 0x16 || op > 0x20)))
    match op with
    | Opcode Dup | Opcode Nop | Between Ldc_i4_0 Ldc_i4 -> true
    | _ -> stores && local <> saved || argument = 0
