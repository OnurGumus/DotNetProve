module DotNetProve.Core.IlOperands

open System
open System.Diagnostics.Contracts
open type System.Reflection.Metadata.ILOpCode
open DotNetProve.Core.IlRules
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// Loop matching needs a value load. An address or a store is insufficient.
[<Pure; NoCompilerInlining>]
let ArgumentLoad op (operand: int) =
    Contract.Requires(op >= 0 && op <= int UInt16.MaxValue)
    Contract.Ensures(Contract.Result<int>() =
        (if op >= 0x02 && op <= 0x05 then op - 2 elif op = 0x0e || op = 0xfe09 then operand else -1))
    match op with
    | Between Ldarg_0 Ldarg_3 -> op - int Ldarg_0
    | Opcode Ldarg | Opcode Ldarg_s -> operand
    | _ -> -1

[<Pure; NoCompilerInlining>]
let ArgumentIndex op operand =
    Contract.Requires(op >= 0 && op <= int UInt16.MaxValue)
    Contract.Ensures(Contract.Result<int>() =
        (if op >= 0x02 && op <= 0x05 then op - 2
         elif op >= 0x0e && op <= 0x10 || op >= 0xfe09 && op <= 0xfe0b then operand
         else -1))
    match op with
    | Opcode Ldarga | Opcode Ldarga_s | Opcode Starg | Opcode Starg_s -> operand
    | _ -> ArgumentLoad op operand

// Address loads identify the slot without reading its value.
[<Pure; NoCompilerInlining>]
let LocalIndex op operand =
    Contract.Requires(op >= 0 && op <= int UInt16.MaxValue)
    Contract.Ensures(Contract.Result<int>() =
        (if op >= 0x06 && op <= 0x0d then (op - 6) % 4
         elif op >= 0x11 && op <= 0x13 || op >= 0xfe0c && op <= 0xfe0e then operand
         else -1))
    match op with
    | Between Ldloc_0 Ldloc_3 -> op - int Ldloc_0
    | Between Stloc_0 Stloc_3 -> op - int Stloc_0
    | Opcode Ldloc | Opcode Ldloc_s | Opcode Stloc | Opcode Stloc_s | Opcode Ldloca | Opcode Ldloca_s -> operand
    | _ -> -1

[<Pure>]
let LoadsLocal op =
    Contract.Requires(op >= 0 && op <= int UInt16.MaxValue)
    Contract.Ensures(Contract.Result<bool>() = (op >= 0x06 && op <= 0x09 || op = 0x11 || op = 0xfe0c))
    match op with
    | Between Ldloc_0 Ldloc_3 | Opcode Ldloc | Opcode Ldloc_s -> true
    | _ -> false

[<Pure; NoCompilerInlining>]
let StoresLocal op =
    Contract.Requires(op >= 0 && op <= int UInt16.MaxValue)
    Contract.Ensures(Contract.Result<bool>() = (op >= 0x0a && op <= 0x0d || op = 0x13 || op = 0xfe0e))
    match op with
    | Between Stloc_0 Stloc_3 | Opcode Stloc | Opcode Stloc_s -> true
    | _ -> false

// Include the four-byte count. Reject overflow before multiplying.
[<Pure; NoCompilerInlining>]
let SwitchSize (count: uint32) =
    Contract.Ensures(int64 (Contract.Result<int>()) =
        (if 4L * (int64 count + 1L) > int64 Int32.MaxValue then -1L else 4L * (int64 count + 1L)))
    if count > uint32 ((Int32.MaxValue - 4) / 4) then -1 else 4 + int count * 4

[<Pure; NoCompilerInlining>]
let InstructionEnd start opcodeBytes operandBytes length =
    Contract.Requires(length >= 0)
    Contract.Requires(opcodeBytes = 1 || opcodeBytes = 2)
    Contract.Ensures(int64 (Contract.Result<int>()) =
        (if start < 0 || operandBytes < 0 || int64 start + int64 opcodeBytes + int64 operandBytes > int64 length
         then -1L else int64 start + int64 opcodeBytes + int64 operandBytes))
    Contract.Ensures(Contract.Result<int>() = -1 ||
                     (Contract.Result<int>() > start && Contract.Result<int>() <= length))
    if start < 0 || start > length - opcodeBytes || operandBytes < 0 then -1
    else
        let operand = start + opcodeBytes
        if operandBytes > length - operand then -1 else operand + operandBytes

// Offset points just past the count. An empty switch falls through.
[<Pure>]
let SwitchEnd offset (count: uint32) length =
    Contract.Requires(offset >= 0 && offset <= length)
    Contract.Ensures(int64 (Contract.Result<int>()) =
        (if int64 offset + 4L * int64 count > int64 length then -1L else int64 offset + 4L * int64 count))
    if count > uint32 ((length - offset) / 4) then -1 else offset + int count * 4

[<Pure>]
let DirectTarget next operand shortForm length =
    Contract.Requires(next >= 0 && next <= length)
    Contract.Requires(not shortForm || operand >= 0 && operand <= 255)
    Contract.Ensures(
        if shortForm then
            int64 (Contract.Result<int>()) =
                (if int64 next + int64 (sbyte operand) >= 0L && int64 next + int64 (sbyte operand) < int64 length
                 then int64 next + int64 (sbyte operand) else -1L)
        else
            int64 (Contract.Result<int>()) =
                (if int64 next + int64 operand >= 0L && int64 next + int64 operand < int64 length
                 then int64 next + int64 operand else -1L))
    ControlFlow.BranchTarget next (BranchDelta operand shortForm) length

[<Pure>]
let InvalidArgument op operand count =
    Contract.Requires(op >= 0 && op <= int UInt16.MaxValue)
    Contract.Requires(count >= 0)
    Contract.Ensures(Contract.Result<int>() =
        (if op >= 2 && op <= 5 && op - 2 >= count then op - 2
         elif (op >= 14 && op <= 16 || op >= 0xfe09 && op <= 0xfe0b) && operand >= count then operand
         else -1))
    let index = ArgumentIndex op operand
    if index < count then -1 else index

[<Pure>]
let InvalidLocal op operand count =
    Contract.Requires(op >= 0 && op <= int UInt16.MaxValue)
    Contract.Requires(count >= 0)
    Contract.Ensures(Contract.Result<int>() =
        (if op >= 6 && op <= 13 && ((op - 6) &&& 3) >= count then (op - 6) &&& 3
         elif (op >= 17 && op <= 19 || op >= 0xfe0c && op <= 0xfe0e) && operand >= count then operand
         else -1))
    let index = LocalIndex op operand
    if index < count then -1 else index

// CLI compressed unsigned integers occupy at most 29 bits.
[<Pure>]
let ArgumentSlots parameters instance =
    Contract.Requires(parameters >= 0 && parameters <= 0x1fffffff)
    Contract.Ensures(int64 (Contract.Result<int>()) = (if instance then int64 parameters + 1L else int64 parameters))
    CallPops parameters instance (int Call)

[<Pure>]
let SignatureMatches method (hasThis: bool) instance =
    Contract.Ensures(Contract.Result<bool>() = not (not method || hasThis && not instance || instance && not hasThis))
    method && hasThis = instance

[<Pure>]
let FallsOffEnd (next: int) length op =
    Contract.Ensures(Contract.Result<bool>() =
        (next = length && op <> 0x27 && op <> 0x2a && op <> 0x2b && op <> 0x38 && op <> 0x7a && op <> 0xdc &&
         op <> 0xdd && op <> 0xde && op <> 0xfe11 && op <> 0xfe12 && op <> 0xfe13 && op <> 0xfe14 &&
         op <> 0xfe16 && op <> 0xfe1a && op <> 0xfe1e))
    next = length && not (Prefix op) && FallsThrough op

[<Pure>]
let SwitchInstructionEnd start (count: uint32) length =
    Contract.Requires(length >= 0)
    Contract.Ensures(int64 (Contract.Result<int>()) =
        (if start < 0 || int64 start + 5L + 4L * int64 count > int64 length then -1L
         else int64 start + 5L + 4L * int64 count))
    InstructionEnd start 1 (SwitchSize count) length
