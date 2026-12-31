module DotNetProve.Core.BlockRules

open System
open System.Diagnostics.Contracts
open type System.Reflection.Metadata.ILOpCode
open DotNetProve.Core.IlRules
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

[<Pure>]
let Window first count size =
    Contract.Ensures(Contract.Result<bool>() = (first >= 0 && size > 0 && int64 first + int64 size <= int64 count))
    first >= 0 && first < count && size > 0 && size <= count - first

[<Pure>]
let LocalSlot (index: int) count =
    Contract.Requires(count >= 0)
    Contract.Ensures(Contract.Result<bool>() = (index >= 0 && index < count))
    uint32 index < uint32 count

// The entry test of an inclusive F# range skips directly to the exit.
[<Pure>]
let RangeEntry jump back (target: int) exit =
    Contract.Ensures(Contract.Result<bool>() =
        (target = exit && (jump = 0x30 || jump = 0x32 || jump = 0x3d || jump = 0x3f) &&
         (back = 0x33 || back = 0x40)))
    let skipsLoop =
        match jump with
        | Opcode Blt | Opcode Blt_s | Opcode Bgt | Opcode Bgt_s -> true
        | _ -> false
    match back with
    | Opcode Bne_un | Opcode Bne_un_s -> skipsLoop && target = exit
    | _ -> false

[<Pure>]
let SeparateTest (test: int) marker back =
    Contract.Ensures(not (Contract.Result<bool>()) = (test <= marker || test > back))
    marker < test && test <= back

[<Pure>]
let Cut guard header test =
    Contract.Ensures(if guard >= 0 then Contract.Result<int>() = header else Contract.Result<int>() = test)
    if guard < 0 then test else header

[<Pure>]
let Inside (offset: int) start finish =
    Contract.Ensures(not (Contract.Result<bool>()) = (offset < start || offset >= finish))
    start <= offset && offset < finish

[<Pure>]
let CacheWindow (start: int) (finish: int) header measure =
    Contract.Ensures(not (Contract.Result<bool>()) = (start < header || finish > measure))
    header <= start && finish <= measure

[<Pure>]
let TestEdge op (target: int) (finish: int) header exit =
    Contract.Ensures(Contract.Result<bool>() = ((op = 0x2d || op = 0x3a) && target = header && finish = exit))
    match op with
    | Opcode Brtrue | Opcode Brtrue_s -> target = header && finish = exit
    | _ -> false

// Ignore the closure initialization store.
[<Pure>]
let LocalAccess op afterClosure =
    Contract.Requires(op >= 0 && op <= int UInt16.MaxValue)
    Contract.Ensures(Contract.Result<int>() =
        (if op >= 10 && op <= 13 || op = 0x13 || op = 0xfe0e then (if afterClosure then 0 else 1) else -1))
    if not (IlOperands.StoresLocal op) then -1 elif afterClosure then 0 else 1

[<Pure>]
let TailCandidate op (pc: int) target blockEnd =
    Contract.Ensures(Contract.Result<bool>() = (pc >= blockEnd && target = 0 && (op = 0x2b || op = 0x38)))
    match op with
    | Opcode Br | Opcode Br_s -> target = 0 && pc >= blockEnd
    | _ -> false

// A unary branch consumes one value. A relational branch consumes two.
[<Pure; NoCompilerInlining>]
let BranchKind op =
    Contract.Ensures(Contract.Result<int>() =
        (if op = 0x2c || op = 0x39 then -1 elif op = 0x2d || op = 0x3a then 1 else 0))
    if not (ExecutionRules.TruthBranch op) then 0
    elif InstructionSemantics.NegatesTest op then -1
    else 1

[<Pure>]
let BranchTest op =
    Contract.Requires(op >= 0x2c && op <= 0x37 || op >= 0x39 && op <= 0x44)
    Contract.Ensures(
        match op with
        | 0x2c | 0x2d | 0x39 | 0x3a -> Contract.Result<string>() = ""
        | _ -> Contract.Result<string>() <> "")
    Contract.Ensures(
        match op with
        | 0x2e | 0x33 | 0x3b | 0x40 -> Contract.Result<string>() = "="
        | _ -> Contract.Result<string>() <> "=")
    Contract.Ensures(Contract.Result<string>() = "" || ExecutionRules.ComparisonKind (Contract.Result<string>()) <> 0)
    if BranchKind op <> 0 then "" else InstructionSemantics.BranchOperator op

[<Pure; NoCompilerInlining>]
let Entry (clause: string) =
    Contract.Ensures(Contract.Result<bool>() =
        (clause = "Requires" || clause = "Assert" || clause = "Assume" ||
         clause = "EndContractBlock" || clause = "Decreases"))
    not (isNull clause) && ControlFlow.EntryClause clause

[<Pure>]
let Ends (clause: string) =
    Contract.Ensures(Contract.Result<bool>() = (clause = "Ensures" || Entry clause))
    not (isNull clause) && ControlFlow.EndsClause clause

[<Pure>]
let Statement op returnsVoid popped =
    Contract.Ensures(Contract.Result<bool>() = (popped || op <> 0x73 && returnsVoid))
    ControlFlow.CallStatement (op = int Newobj) returnsVoid popped

// Overlapping OldValue expressions cannot move the cursor backwards.
[<Pure>]
let Resume current callEnd =
    Contract.Ensures(Contract.Result<int>() >= current && Contract.Result<int>() >= callEnd)
    Contract.Ensures(Contract.Result<int>() = current || Contract.Result<int>() = callEnd)
    max current callEnd
