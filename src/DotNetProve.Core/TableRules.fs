module DotNetProve.Core.TableRules

open System
open System.Diagnostics.Contracts
open DotNetProve.Core.EvidenceRules
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// Boolean occupies a byte in memory and a single bit in a packed entry.
[<Pure; NoCompilerInlining>]
let EntryBits boolean storageBits =
    Contract.Requires(storageBits >= 0)
    Contract.Ensures(Contract.Result<int>() >= 0)
    Contract.Ensures(Contract.Result<int>() = (if boolean then 1 else storageBits))
    if boolean then 1 else storageBits

// Zero means the key space imposes no tighter bound than Int32.MaxValue.
// A zero-bit key still has one possible value.
[<Pure; NoCompilerInlining>]
let Capacity scalar boolean bits =
    Contract.Requires(bits >= 0)
    Contract.Ensures(Contract.Result<uint64>() =
        (if not scalar then 0UL
         elif boolean then 2UL
         elif bits >= 31 then 0UL
         elif bits = 0 then 1UL
         else QueryRules.wordMask bits + 1UL))
    Contract.Ensures(Contract.Result<uint64>() <= uint64 Int32.MaxValue)
    let width = EntryBits boolean bits
    if scalar && width < 31 then 1UL <<< width else 0UL

[<Pure>]
let CountLimit scalar boolean bits =
    Contract.Requires(bits >= 0)
    Contract.Ensures(Contract.Result<int>() =
        (if not scalar then Int32.MaxValue
         elif boolean then 2
         elif bits >= 31 then Int32.MaxValue
         else 1 <<< bits))
    match Capacity scalar boolean bits with
    | 0UL -> Int32.MaxValue
    | count -> Checked.int count

[<Pure>]
let SupportedSlot scalar structure bits pointer key integer =
    Contract.Ensures(Contract.Result<bool>() = not (structure || not scalar || bits > 64 || pointer || key && not integer))
    scalar && not structure && bits <= 64 && not pointer && (not key || integer)

[<Pure>]
let MayAllocate (op: string) persistent =
    Contract.Requires(not (isNull op))
    Contract.Ensures(Contract.Result<bool>() =
        (op = "Singleton" || op = "OfList" || op = "TryFind" || op = "set_Item" ||
         op = "TryAdd" || op = "Add" || persistent && op = "Remove"))
    match op with
    | "Add" | "TryAdd" | "set_Item" | "Singleton" | "OfList" | "TryFind" -> true
    | "Remove" -> persistent
    | _ -> false

[<Pure>]
let ValidSignature arity map isModule instance =
    Contract.Ensures(Contract.Result<bool>() =
        ((arity = 1 && not map || arity = 2 && map) && (isModule || instance)))
    arity = (if map then 2 else 1) && (isModule || instance)

// A module call passes the table last, except for a constructor such as Singleton.
[<Pure>]
let ArgumentCount parameters isModule singleton =
    Contract.Requires(parameters >= 0)
    Contract.Ensures(Contract.Result<int>() >= -1 && Contract.Result<int>() <= parameters)
    Contract.Ensures(if isModule && not singleton then int64 (Contract.Result<int>()) + 1L = int64 parameters
                     else Contract.Result<int>() = parameters)
    parameters - (if isModule && not singleton then 1 else 0)

[<Pure; NoCompilerInlining>]
let ReadsValue (op: string) arguments =
    Contract.Requires(not (isNull op))
    Contract.Ensures(Contract.Result<bool>() =
        (op = "Find" || op = "TryFind" || op = "get_Item" || op = "TryGetValue" || arguments = 2 && op = "Remove"))
    match op with
    | "get_Item" | "Find" | "TryFind" | "TryGetValue" -> true
    | "Remove" -> arguments = 2
    | _ -> false

// A key consumes the first argument. A map insertion or an out location
// needs the second one as well.
[<Pure>]
let KeyOperation (op: string) arguments map =
    Contract.Requires(not (isNull op))
    Contract.Ensures(Contract.Result<bool>() =
        (arguments >= 1 && arguments <= 2 &&
            (op = "Contains" || op = "ContainsKey" || op = "get_Item" || op = "Find" || op = "TryFind" ||
             op = "Remove" || arguments = 2 && op = "TryGetValue" ||
             (not map || arguments = 2) && (op = "Add" || op = "TryAdd" || op = "set_Item" || op = "Singleton"))))
    match arguments with
    | PositiveUpTo 2 ->
        match op with
        | "Contains" | "ContainsKey" | "Remove" -> true
        | "TryGetValue" -> arguments = 2
        | "Add" | "TryAdd" | "set_Item" | "Singleton" -> not map || arguments = 2
        | _ -> ReadsValue op arguments
    | _ -> false

[<Pure>]
let ReportsChange remove tryAdd map =
    Contract.Ensures(Contract.Result<bool>() = not (map && not remove && not tryAdd))
    remove || tryAdd || not map
