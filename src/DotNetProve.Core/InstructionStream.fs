module DotNetProve.Core.InstructionStream

open System
open System.Diagnostics.Contracts
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// Decode operands without crossing the method boundary or accessing
// undeclared slots. Offsets and counts use -1 for invalid input.
[<Pure>]
let ArgumentCount parameters instance =
    Contract.Ensures(
        if parameters < 0 || parameters > 0x1fffffff then Contract.Result<int>() = -1
        elif instance then Contract.Result<int>() = parameters + 1
        else Contract.Result<int>() = parameters)
    Contract.Ensures(Contract.Result<int>() >= -1 && Contract.Result<int>() <= 0x20000000)
    if uint32 parameters > 0x1fffffffu then -1 else IlOperands.ArgumentSlots parameters instance

[<Pure>]
let TableEnd (offset: int) (entries: uint32) (length: int) =
    Contract.Ensures((Contract.Result<int>() = -1) = (offset < 0 || int64 offset + 4L * int64 entries > int64 length))
    Contract.Ensures(Contract.Result<int>() = -1 ||
        Contract.Result<int>() >= offset && Contract.Result<int>() <= length &&
        int64 (Contract.Result<int>() - offset) = 4L * int64 entries)
    if offset < 0 || offset > length then -1 else IlOperands.SwitchEnd offset entries length

[<Pure>]
let Next (start: int) (op: uint16) (entries: uint32) (length: int) =
    Contract.Ensures(Contract.Result<int>() = -1 ||
        Contract.Result<int>() > start && Contract.Result<int>() <= length && start >= 0)
    Contract.Ensures(op <> 0x45us ||
        (if start < 0 || int64 start + 5L + 4L * int64 entries > int64 length then Contract.Result<int>() = -1
         else int64 (Contract.Result<int>()) = int64 start + 5L + 4L * int64 entries))
    Contract.Ensures(op = 0x45us || length < 0 || Contract.Result<int>() = DecodeRules.FixedEnd start (int op) length)
    if length < 0 then -1
    elif op = 0x45us then IlOperands.SwitchInstructionEnd start entries length
    else DecodeRules.FixedEnd start (int op) length

// A negative displacement can mask an invalid base. Check both.
[<Pure; NoCompilerInlining>]
let Target (baseOffset: int) (delta: int) (length: int) =
    Contract.Ensures((Contract.Result<int>() = -1) =
        (baseOffset < 0 || baseOffset > length || int64 baseOffset + int64 delta < 0L ||
         int64 baseOffset + int64 delta >= int64 length))
    Contract.Ensures(Contract.Result<int>() = -1 ||
        Contract.Result<int>() >= 0 && Contract.Result<int>() < length &&
        int64 (Contract.Result<int>()) = int64 baseOffset + int64 delta)
    if baseOffset < 0 || baseOffset > length then -1 else ControlFlow.BranchTarget baseOffset delta length

[<Pure>]
let FoldTarget (baseOffset: int) (delta: int) (length: int) =
    Contract.Ensures(int64 (Contract.Result<int>()) =
        (if baseOffset < 0 || delta < 0 || int64 baseOffset + int64 delta >= int64 length then -1L
         else int64 baseOffset + int64 delta))
    if baseOffset < 0 || baseOffset > length then -1 else ControlFlow.ForwardTarget baseOffset delta length

[<Pure>]
let Jump op baseOffset operand length =
    Contract.Ensures(not (IlRules.DirectBranch op) || baseOffset < 0 || baseOffset > length ||
        (if InstructionSemantics.ShortBranch op then Contract.Result<int>() = Target baseOffset (int (sbyte operand)) length
         else Contract.Result<int>() = Target baseOffset operand length))
    Contract.Ensures(IlRules.DirectBranch op || Contract.Result<int>() = -1)
    Contract.Ensures(Contract.Result<int>() = -1 || Contract.Result<int>() >= 0 && Contract.Result<int>() < length)
    if not (IlRules.DirectBranch op) || baseOffset < 0 || baseOffset > length then -1
    else
        let small = InstructionSemantics.ShortBranch op
        IlOperands.DirectTarget baseOffset (if small then operand &&& 255 else operand) small length

[<Pure>]
let ValidTarget target length =
    Contract.Ensures(not (Contract.Result<bool>()) = (target < 0 || target >= length))
    target >= 0 && target < length

[<Pure>]
let MissingEnd length prefix =
    Contract.Ensures(not (Contract.Result<bool>()) = (length > 0 && not prefix))
    length <= 0 || prefix

[<Pure>]
let LocalBytes (op: int) =
    Contract.Ensures(Contract.Result<int>() =
        (if op >= 6 && op <= 13 then 0
         elif op >= 17 && op <= 19 then 1
         elif op >= 0xfe0c && op <= 0xfe0e then 2
         else -1))
    if uint32 op <= 65535u then DecodeRules.LocalOperandSize op else -1

[<Pure>]
let Local (op: uint16) operand =
    Contract.Ensures(Contract.Result<int>() =
        (if op >= 6us && op <= 13us then (int op - 6) &&& 3
         elif op >= 17us && op <= 19us then operand &&& 255
         elif op >= 0xfe0cus && op <= 0xfe0eus then operand &&& 65535
         else -1))
    Contract.Ensures(Contract.Result<int>() >= -1 && Contract.Result<int>() <= 65535)
    match DecodeRules.LocalOperandSize (int op) with
    | size when size < 0 -> -1
    | 1 -> IlOperands.LocalIndex (int op) (int (byte operand))
    | _ -> IlOperands.LocalIndex (int op) (int (uint16 operand))

[<Pure>]
let Argument (op: uint16) operand =
    Contract.Ensures(Contract.Result<int>() =
        (if op >= 2us && op <= 5us then int op - 2
         elif op = 0x0eus then operand &&& 255
         elif op = 0xfe09us then operand &&& 65535
         else -1))
    Contract.Ensures(Contract.Result<int>() >= -1 && Contract.Result<int>() <= 65535)
    IlOperands.ArgumentLoad (int op) (if op = 0x0eus then int (byte operand) else int (uint16 operand))

// Address loads identify a slot without reading or overwriting the local.
[<Pure>]
let LocalAction (op: uint16) =
    Contract.Ensures((Contract.Result<int>() = 1) = (op >= 6us && op <= 9us || op = 0x11us || op = 0xfe0cus))
    Contract.Ensures((Contract.Result<int>() = -1) = (op >= 10us && op <= 13us || op = 0x13us || op = 0xfe0eus))
    Contract.Ensures(Contract.Result<int>() >= -1 && Contract.Result<int>() <= 1)
    if IlOperands.LoadsLocal (int op) then 1
    elif IlOperands.StoresLocal (int op) then -1
    else 0

[<Pure; NoCompilerInlining>]
let IsArgument (op: uint16) =
    Contract.Ensures(Contract.Result<bool>() =
        (op >= 2us && op <= 5us || op >= 14us && op <= 16us || op >= 0xfe09us && op <= 0xfe0bus))
    IlOperands.ArgumentIndex (int op) 0 >= 0

[<Pure>]
let BadSlot (op: uint16) (operand: uint16) arguments locals =
    Contract.Ensures(arguments < 0 || locals < 0 || Contract.Result<int>() =
        (if IsArgument op then IlOperands.InvalidArgument (int op) (int operand) arguments
         else IlOperands.InvalidLocal (int op) (int operand) locals))
    Contract.Ensures(Contract.Result<int>() >= -1 && Contract.Result<int>() <= 65535)
    if arguments < 0 || locals < 0 then -1
    else
        let arg = IlOperands.InvalidArgument (int op) (int operand) arguments
        if arg < 0 then IlOperands.InvalidLocal (int op) (int operand) locals else arg

// A switch needs the variable-length decoder.
[<Pure>]
let Operand (op: uint16) =
    Contract.Ensures(Contract.Result<int>() = (if op = 0x45us then -1 else DecodeRules.FixedOperandSize (int op)))
    Contract.Ensures(Contract.Result<int>() = -1 || Contract.Result<int>() = 0 || Contract.Result<int>() = 1 ||
        Contract.Result<int>() = 2 || Contract.Result<int>() = 4 || Contract.Result<int>() = 8)
    if op = 0x45us then -1 else DecodeRules.FixedOperandSize (int op)

[<Pure>]
let Receiver op depth virtualDepth =
    Contract.Ensures(Contract.Result<int>() = -1 || Contract.Result<int>() >= 0 && Contract.Result<int>() < depth)
    Contract.Ensures(op <> 0x6f || Contract.Result<int>() =
        (if virtualDepth < 0 || virtualDepth >= depth then -1 else depth - 1 - virtualDepth))
    Contract.Ensures(op = 0x6f || depth < 0 ||
        Contract.Result<int>() = ExecutionRules.ReceiverIndex depth (IlRules.ReceiverDepth op))
    if depth <= 0 then -1
    else ExecutionRules.ReceiverIndex depth (if op = 0x6f then virtualDepth else IlRules.ReceiverDepth op)

[<Pure>]
let ArgumentWindow parameters instance op depth =
    Contract.Ensures(Contract.Result<int>() >= 0 &&
        (if depth < 0 then Contract.Result<int>() = 0 else Contract.Result<int>() <= depth))
    Contract.Ensures(
        if parameters < 0 || parameters = Int32.MaxValue || depth <= 0 then Contract.Result<int>() = 0
        elif instance && op <> 0x73 then int64 (Contract.Result<int>()) = Math.Min(int64 depth, int64 parameters + 1L)
        else int64 (Contract.Result<int>()) = Math.Min(int64 depth, int64 parameters))
    if parameters < 0 || parameters = Int32.MaxValue || depth <= 0 then 0
    else ExecutionRules.CallWindow parameters instance op depth

[<Pure>]
let ImplicitInt op =
    Contract.Ensures(Contract.Result<int>() = (if op < 0x15 || op > 0x1e then Int32.MinValue else op - 0x16))
    Contract.Ensures(Contract.Result<int>() = Int32.MinValue || Contract.Result<int>() >= -1 && Contract.Result<int>() <= 8)
    if op >= 0x15 && op <= 0x1e then IlRules.SmallConstant op else Int32.MinValue
