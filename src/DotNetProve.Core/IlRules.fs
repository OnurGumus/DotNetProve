module DotNetProve.Core.IlRules

open System
open System.Diagnostics.Contracts
open System.Reflection.Metadata
open type System.Reflection.Metadata.ILOpCode
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// Keep the input at Int32 width. Narrowing to the enum's UInt16 could
// turn an invalid instruction into a permitted one.
[<Pure; NoCompilerInlining>]
let internal (|Opcode|_|) (code: ILOpCode) (op: int) =
    Contract.Ensures(not (Contract.Result<bool>()) = (int code <> op))
    op = int code

[<Pure; NoCompilerInlining>]
let internal (|Between|_|) (first: ILOpCode) (last: ILOpCode) (op: int) =
    Contract.Ensures(not (Contract.Result<bool>()) = (op < int first || op > int last))
    int first <= op && op <= int last

// The numeric encodings in the contracts are independent of the enum names.
[<Pure; NoCompilerInlining>]
let Prefix op =
    Contract.Ensures(Contract.Result<bool>() =
        (op = 0xfe12 || op = 0xfe13 || op = 0xfe14 || op = 0xfe16 || op = 0xfe1e))
    match op with
    | Opcode Unaligned | Opcode Volatile | Opcode Tail | Opcode Constrained | Opcode Readonly -> true
    | _ -> false

[<Pure; NoCompilerInlining>]
let FallsThrough op =
    Contract.Ensures(not (Contract.Result<bool>()) =
        (op = 0x27 || op = 0x2a || op = 0x2b || op = 0x38 || op = 0x7a || op = 0xdc || op = 0xdd ||
         op = 0xde || op = 0xfe11 || op = 0xfe1a))
    match op with
    | Opcode Ret | Opcode Br | Opcode Br_s | Opcode Jmp | Opcode Leave | Opcode Leave_s
    | Opcode Throw | Opcode Rethrow | Opcode Endfinally | Opcode Endfilter -> false
    | _ -> true

[<Pure>]
let DirectBranch op =
    Contract.Ensures(Contract.Result<bool>() = (op >= 0x2b && op <= 0x44 || op = 0xdd || op = 0xde))
    match op with
    | Between Br_s Blt_un | Opcode Leave | Opcode Leave_s -> true
    | _ -> false

[<Pure; NoCompilerInlining>]
let BranchDelta operand shortForm =
    Contract.Requires(not shortForm || operand >= 0 && operand <= 255)
    Contract.Ensures(Contract.Result<int>() = (if shortForm && operand >= 128 then operand - 256 else operand))
    if shortForm then int (sbyte operand) else operand

[<Pure; NoCompilerInlining>]
let SmallConstant op =
    Contract.Requires(op >= 0x15 && op <= 0x1e)
    Contract.Ensures(Contract.Result<int>() >= -1 && Contract.Result<int>() <= 8)
    Contract.Ensures(Contract.Result<int>() + 22 = op)
    op - int Ldc_i4_0

// Newobj creates its own receiver, even for an instance constructor.
[<Pure; NoCompilerInlining>]
let CallPops parameters hasThis (op: int) =
    Contract.Requires(parameters >= 0 && parameters < Int32.MaxValue)
    Contract.Ensures(Contract.Result<int>() - parameters = (if op = 0x73 || not hasThis then 0 else 1))
    if hasThis && op <> int Newobj then parameters + 1 else parameters

[<Pure>]
let CallPushes returnsVoid op =
    Contract.Ensures(Contract.Result<int>() = (if returnsVoid && op <> 0x73 then 0 else 1))
    if op = int Newobj || not returnsVoid then 1 else 0

// Receiver depth below the stack top. Callvirt needs the resolved signature.
[<Pure>]
let ReceiverDepth op =
    Contract.Ensures(Contract.Result<int>() =
        (if op = 0x74 || op = 0x75 || op = 0x7b || op = 0x7c || op = 0x8e || op = 0xa5 || op = 0xfe07 then 0
         elif op = 0x7d || op >= 0x8f && op <= 0x9a || op = 0xa3 then 1
         elif op >= 0x9b && op <= 0xa2 || op = 0xa4 then 2
         else -1))
    match op with
    | Opcode Ldfld | Opcode Ldflda | Opcode Isinst | Opcode Castclass
    | Opcode Unbox_any | Opcode Ldvirtftn | Opcode Ldlen -> 0
    | Opcode Stfld | Between Ldelema Ldelem_ref | Opcode Ldelem -> 1
    | Between Stelem_i Stelem_ref | Opcode Stelem -> 2
    | _ -> -1

[<Pure>]
let SignedLoad op =
    Contract.Requires(op >= 0x46 && op <= 0x4d || op >= 0x90 && op <= 0x97)
    Contract.Ensures(Contract.Result<bool>() =
        (op = 0x46 || op = 0x48 || op = 0x4a || op = 0x4c || op = 0x4d ||
         op = 0x90 || op = 0x92 || op = 0x94 || op = 0x96 || op = 0x97))
    match op with
    | Opcode Ldind_u1 | Opcode Ldind_u2 | Opcode Ldind_u4
    | Opcode Ldelem_u1 | Opcode Ldelem_u2 | Opcode Ldelem_u4 -> false
    | _ -> true

// There is no distinct unsigned encoding for 64-bit or native loads.
[<Pure>]
let TypedLoad op =
    Contract.Ensures(not (Contract.Result<bool>()) = (op = 0x4c || op = 0x4d || op = 0x96 || op = 0x97))
    match op with
    | Opcode Ldind_i8 | Opcode Ldind_i | Opcode Ldelem_i8 | Opcode Ldelem_i -> false
    | _ -> true

[<Pure>]
let StoreBytes op nativeWidth elementBits =
    Contract.Requires(nativeWidth = 16 || nativeWidth = 32 || nativeWidth = 64)
    Contract.Ensures(Contract.Result<int>() =
        (if op = 0x52 || op = 0x9c then 1
         elif op = 0x53 || op = 0x9d then 2
         elif op = 0x54 || op = 0x56 || op = 0x9e || op = 0xa0 then 4
         elif op = 0x55 || op = 0x57 || op = 0x9f || op = 0xa1 then 8
         elif op = 0xdf || op = 0x9b then nativeWidth / 8
         elif op = 0xa4 then elementBits / 8
         else 0))
    if uint32 op > uint32 UInt16.MaxValue then 0
    else
        match LanguagePrimitives.EnumOfValue<uint16, ILOpCode> (uint16 op) with
        | ILOpCode.Stind_i1 | ILOpCode.Stelem_i1 -> 1
        | ILOpCode.Stind_i2 | ILOpCode.Stelem_i2 -> 2
        | ILOpCode.Stind_i4 | ILOpCode.Stind_r4 | ILOpCode.Stelem_i4 | ILOpCode.Stelem_r4 -> 4
        | ILOpCode.Stind_i8 | ILOpCode.Stind_r8 | ILOpCode.Stelem_i8 | ILOpCode.Stelem_r8 -> 8
        | ILOpCode.Stind_i | ILOpCode.Stelem_i -> nativeWidth / 8
        | ILOpCode.Stelem -> elementBits / 8
        | _ -> 0

// Only explicit local operations may run as a single worker step.
[<Pure; NoCompilerInlining>]
let WorkerInstruction op =
    Contract.Ensures(Contract.Result<bool>() =
        (op = 0x00 || op = 0xfe14 || op = 0x14 || op = 0x7b || op = 0x25 || op = 0x26 ||
         op >= 0x02 && op <= 0x0d || op = 0xfe09 || op = 0x0e || op = 0xfe0b || op = 0x10 ||
         op = 0xfe0c || op = 0x11 || op = 0xfe0e || op = 0x13 || op >= 0x15 && op <= 0x21 ||
         op = 0x6a || op = 0x6e || op = 0xd3 || op = 0xe0 ||
         op >= 0x58 && op <= 0x66 || op >= 0xd6 && op <= 0xdb || op >= 0xfe01 && op <= 0xfe05))
    match op with
    | Opcode Nop | Opcode Tail | Opcode Ldnull | Opcode Ldfld | Opcode Dup | Opcode Pop
    | Between Ldarg_0 Stloc_3 | Opcode Ldarg | Opcode Ldarg_s | Opcode Starg | Opcode Starg_s
    | Opcode Ldloc | Opcode Ldloc_s | Opcode Stloc | Opcode Stloc_s
    | Between Ldc_i4_m1 Ldc_i8 | Opcode Conv_i8 | Opcode Conv_u8 | Opcode Conv_i | Opcode Conv_u
    | Between Add Not | Between Add_ovf Sub_ovf_un | Between Ceq Clt_un -> true
    | _ -> false

// Branch targets and resolved calls are checked separately.
[<Pure>]
let AnnotationInstruction op =
    Contract.Ensures(Contract.Result<bool>() =
        (op = 0x00 || op = 0x25 || op = 0x14 || op = 0x8e || op = 0x7b || op = 0xfe06 ||
         op >= 0x02 && op <= 0x09 || op = 0xfe09 || op = 0x0e || op = 0xfe0c || op = 0x11 ||
         op >= 0x15 && op <= 0x23 || op >= 0x58 && op <= 0x6e || op = 0xe0 || op = 0xd3 || op = 0xd2 ||
         op = 0xd1 || op >= 0xfe01 && op <= 0xfe05 || op >= 0x90 && op <= 0x97 || op = 0xa3))
    match op with
    | Opcode Nop | Opcode Dup | Opcode Ldnull | Opcode Ldlen | Opcode Ldfld | Opcode Ldftn
    | Between Ldarg_0 Ldloc_3 | Opcode Ldarg | Opcode Ldarg_s | Opcode Ldloc | Opcode Ldloc_s
    | Between Ldc_i4_m1 Ldc_r8 | Between Add Conv_u8 | Opcode Conv_u | Opcode Conv_i
    | Opcode Conv_u1 | Opcode Conv_u2 | Between Ceq Clt_un
    | Between Ldelem_i1 Ldelem_i | Opcode Ldelem -> true
    | _ -> false

// Straight-line operands of OldValue inside a quantifier.
[<Pure>]
let OldValueInstruction op =
    Contract.Ensures(Contract.Result<bool>() =
        (op = 0x02 || op = 0x03 || op = 0xfe09 || op = 0x0e || op >= 0x15 && op <= 0x23 || op = 0x8e ||
         op >= 0x90 && op <= 0x99 || op = 0xa3 || op >= 0x58 && op <= 0x5a || op = 0x69 || op = 0x6a))
    match op with
    | Opcode Ldarg_0 | Opcode Ldarg_1 | Opcode Ldarg | Opcode Ldarg_s
    | Between Ldc_i4_m1 Ldc_r8 | Opcode Ldlen | Between Ldelem_i1 Ldelem_r8 | Opcode Ldelem
    | Opcode Add | Opcode Sub | Opcode Mul | Opcode Conv_i4 | Opcode Conv_i8 -> true
    | _ -> false

// Single-byte load opcodes admitted between ldnull and a comparison.
[<Pure>]
let PlainLoad op =
    Contract.Ensures(Contract.Result<bool>() = (op >= 0x02 && op <= 0x09 || op = 0x0e || op = 0x11))
    match op with
    | Between Ldarg_0 Ldloc_3 | Opcode Ldarg_s | Opcode Ldloc_s -> true
    | _ -> false

[<Pure>]
let ConsumesReceiver op =
    Contract.Ensures(Contract.Result<bool>() =
        (op = 0x26 || op = 0x7b || op = 0x7c || op = 0xfe01 || op = 0xfe03))
    match op with
    | Opcode Pop | Opcode Ldfld | Opcode Ldflda | Opcode Ceq | Opcode Cgt_un -> true
    | _ -> false

[<Pure>]
let CheckedArithmetic op =
    Contract.Ensures(Contract.Result<bool>() = (op >= 0xd6 && op <= 0xdb))
    match op with
    | Opcode Add_ovf | Opcode Add_ovf_un | Opcode Mul_ovf | Opcode Mul_ovf_un
    | Opcode Sub_ovf | Opcode Sub_ovf_un -> true
    | _ -> false

// List induction also checks argument and local indices and forward branches.
[<Pure>]
let InductionInstruction op =
    Contract.Ensures(Contract.Result<bool>() =
        (op = 0x2a || op = 0x00 || op = 0x58 || op = 0x59 || op = 0xd6 || op >= 0x15 && op <= 0x20))
    match op with
    | Opcode Ret | Opcode Nop | Opcode Add | Opcode Sub | Opcode Add_ovf
    | Between Ldc_i4_m1 Ldc_i4 -> true
    | _ -> false

// Checked conversions can throw without changing the loop state.
[<Pure>]
let PredicateInstruction op =
    Contract.Ensures(Contract.Result<bool>() =
        (op = 0x08 || op = 0x00 || op >= 0x15 && op <= 0x21 || op >= 0x58 && op <= 0x66 ||
         op >= 0x82 && op <= 0x8b || op >= 0xb3 && op <= 0xba || op = 0xd4 || op = 0xd5 ||
         op >= 0xfe01 && op <= 0xfe05))
    match op with
    | Opcode Ldloc_2 | Opcode Nop | Between Ldc_i4_m1 Ldc_i8 | Between Add Not
    | Between Conv_ovf_i1_un Conv_ovf_u_un | Between Conv_ovf_i1 Conv_ovf_u8
    | Opcode Conv_ovf_i | Opcode Conv_ovf_u | Between Ceq Clt_un -> true
    | _ -> false
