module DotNetProve.Core.ControlFlow

open System.Diagnostics.Contracts
open type System.Reflection.Metadata.ILOpCode
open DotNetProve.Core.IlRules
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// Trace the stack backwards from an OldValue. Even Int32.MaxValue
// instructions popping Int32.MaxValue slots each fit in the accumulator.
[<Pure>]
let PreviousDepth (need: int64) pops pushes =
    Contract.Requires(need > 0L && need <= (1L <<< 62))
    Contract.Requires(pops >= 0 && pushes >= 0)
    Contract.Ensures(Contract.Result<int64>() + int64 pushes = need + int64 pops)
    Contract.Ensures(Contract.Result<int64>() >= need - int64 pushes && Contract.Result<int64>() <= need + int64 pops)
    need + int64 pops - int64 pushes

// The displacement is relative to the instruction end, including for a
// switch table. Reject an invalid target before adding in Int32.
[<Pure; NoCompilerInlining>]
let BranchTarget next delta length =
    Contract.Requires(0 <= next && next <= length)
    Contract.Ensures(int64 (Contract.Result<int>()) =
        (if int64 next + int64 delta >= 0L && int64 next + int64 delta < int64 length
         then int64 next + int64 delta else -1L))
    if delta < -next || delta >= length - next then -1 else next + delta

// A fold's switch may jump to the next instruction or a later one.
[<Pure>]
let ForwardTarget next delta length =
    Contract.Requires(0 <= next && next <= length)
    Contract.Ensures(int64 (Contract.Result<int>()) =
        (if delta < 0 || int64 next + int64 delta >= int64 length then -1L else int64 next + int64 delta))
    if delta < 0 then -1 else BranchTarget next delta length

[<Pure; NoCompilerInlining>]
let EntryClause (name: string) =
    Contract.Requires(not (isNull name))
    Contract.Ensures(Contract.Result<bool>() =
        (name = "Requires" || name = "Assume" || name = "Assert" || name = "EndContractBlock" || name = "Decreases"))
    match name with
    | "Requires" | "Assume" | "Assert" | "EndContractBlock" | "Decreases" -> true
    | _ -> false

[<Pure; NoCompilerInlining>]
let EndsClause (name: string) =
    Contract.Requires(not (isNull name))
    Contract.Ensures(Contract.Result<bool>() =
        (name = "Requires" || name = "Ensures" || name = "EndContractBlock" ||
         name = "Assert" || name = "Assume" || name = "Decreases"))
    name = "Ensures" || EntryClause name

[<Pure>]
let ScanBackEdge op (pc: int) target =
    Contract.Ensures(Contract.Result<bool>() =
        (target < pc && (op = 0x2b || op = 0x38 || op = 0x2d || op = 0x3a)))
    match op with
    | Opcode Br | Opcode Br_s | Opcode Brtrue | Opcode Brtrue_s -> target < pc
    | _ -> false

// Intervals use IL offsets. A missing direct branch has target -1.
[<Pure>]
let ReturnsToContract (pc: int) target finish =
    Contract.Ensures(not (Contract.Result<bool>()) = (pc < finish || target >= finish))
    pc >= finish && target < finish

[<Pure>]
let EscapesClause (local: int) readLocal (pc: int) start finish =
    Contract.Ensures(not (Contract.Result<bool>()) = (local <> readLocal || start <= pc && pc < finish))
    local = readLocal && (pc < start || pc >= finish)

[<Pure>]
let CrossesClause (target: int) setup (sourcePart: int) targetPart =
    Contract.Ensures(not (Contract.Result<bool>()) = (target >= setup && sourcePart = targetPart))
    target < setup || sourcePart <> targetPart

[<Pure; NoCompilerInlining>]
let CallStatement constructor returnsVoid popped =
    Contract.Ensures(not (Contract.Result<bool>()) = (not popped && (constructor || not returnsVoid)))
    if constructor then popped else returnsVoid || popped

[<Pure>]
let BranchInOperand (pc: int) targets start finish =
    Contract.Ensures(not (Contract.Result<bool>()) = (targets <= 0 || pc < start || pc >= finish))
    pc >= start && pc < finish && targets > 0

[<Pure>]
let SkipsEvaluation (target: int) start last =
    Contract.Ensures(not (Contract.Result<bool>()) = (target <= start || target > last))
    target > start && target <= last

[<Pure>]
let LoopBackEdge (pc: int) target marker =
    Contract.Ensures(not (Contract.Result<bool>()) = (pc <= marker || target < 0 || target > marker))
    pc > marker && target >= 0 && target <= marker

[<Pure>]
let OverlapsParent (entry: int) (exit: int) body test parentExit =
    Contract.Ensures(not (Contract.Result<bool>()) = (entry >= body && exit <= test && exit < parentExit))
    entry < body || exit > test || exit >= parentExit

[<Pure>]
let EntersLoop (target: int) header test exit =
    Contract.Ensures(not (Contract.Result<bool>()) = (target < header || target >= exit || target = test))
    target >= header && target < exit && target <> test

[<Pure>]
let CrossesAnnotation (pc: int) target start finish =
    Contract.Ensures(not (Contract.Result<bool>()) =
        (pc < start || pc >= finish || target < 0 || pc < target && target <= finish))
    pc >= start && pc < finish && target >= 0 && (target <= pc || target > finish)

[<Pure>]
let BypassesTest (pc: int) target test exit =
    Contract.Ensures(not (Contract.Result<bool>()) = (pc >= test || target <= test || target >= exit))
    pc < test && target > test && target < exit

[<Pure>]
let ExtraBackEdge pc (finish: int) target header exit =
    Contract.Ensures(not (Contract.Result<bool>()) =
        (target < 0 || target > pc || target = header && finish = exit))
    target >= 0 && target <= pc && not (finish = exit && target = header)

[<Pure>]
let ObservesTestLocal (pc: int) (target: int) sameLocal store load branch =
    Contract.Ensures(not (Contract.Result<bool>()) =
        (target <> load && target <> branch && (not sameLocal || pc = store || pc = load)))
    target = load || target = branch || sameLocal && pc <> store && pc <> load

[<Pure>]
let InvalidContinuation (pc: int) target success failure =
    Contract.Ensures(not (Contract.Result<bool>()) = (target > pc && (target <= success || target = failure)))
    target <= pc || target > success && target <> failure

[<Pure>]
let OverwritesScan (slot: int) found index array =
    Contract.Ensures(not (Contract.Result<bool>()) =
        (slot <> found && (found < 0 || slot <> index && slot <> array)))
    slot = found || found >= 0 && (slot = index || slot = array)
