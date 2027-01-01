module DotNetProve.Core.IlDecoder

open System
open System.Collections.Generic
open System.Reflection
open System.Reflection.Metadata
open System.Runtime.InteropServices

// Unrelated operands belong to their own decoders. Do not advance the
// caller's reader unless the local index is encoded in the operand.
let ReadLocal op (il: byref<BlobReader>) =
    match InstructionStream.LocalBytes op with
    | -1 -> -1
    | 0 -> InstructionStream.Local (uint16 op) 0
    | 1 -> int (il.ReadByte())
    | 2 -> int (il.ReadUInt16())
    | _ -> raise (BadImageFormatException "invalid local operand size")

// The base offset follows the count. Reject truncation before allocation.
let ReadSwitch (il: byref<BlobReader>) (tableEnd: outref<int>) =
    let count = il.ReadUInt32()
    tableEnd <- InstructionStream.TableEnd il.Offset count il.Length
    if tableEnd < 0 then raise (BadImageFormatException "invalid switch table")
    int count

let SkipSwitch (il: byref<BlobReader>) =
    let mutable tableEnd = 0
    ReadSwitch &il &tableEnd |> ignore
    il.Offset <- tableEnd

let private invalid (offset: int) message =
    raise (BadImageFormatException $"{message} at IL_{offset:x4}")

let private readOpcode (il: byref<BlobReader>) start =
    let op =
        match il.ReadByte() with
        | 0xfeuy when il.RemainingBytes = 0 -> invalid start "truncated opcode"
        | 0xfeuy -> 0xfe00us ||| uint16 (il.ReadByte())
        | first -> uint16 first
    let code = LanguagePrimitives.EnumOfValue<uint16, ILOpCode> op
    if not (Enum.IsDefined code) then invalid start "unknown opcode"
    code

// Validate every instruction, including unreachable code. A target can
// land on the first prefix but never inside a prefix chain. This reader
// is a copy, unlike the operand readers above.
let BranchTargets (reader: BlobReader) ([<Optional>] slots: Nullable<struct (int * int)>) =
    let mutable il = reader
    let targets = HashSet<int>()
    if slots.HasValue then
        let struct (arguments, locals) = slots.Value
        if arguments < 0 || locals < 0 then raise (BadImageFormatException "negative slot count")
    let starts = Array.zeroCreate<bool> il.Length
    let mutable prefixed = false
    while il.RemainingBytes > 0 do
        let start = il.Offset
        starts[start] <- not prefixed
        let code = readOpcode &il start
        let op = int code
        let entries =
            match code with
            | ILOpCode.Switch when il.RemainingBytes < 4 -> invalid start "truncated switch count"
            | ILOpCode.Switch -> il.ReadUInt32()
            | _ -> 0u
        let next = InstructionStream.Next start (uint16 code) entries il.Length
        if next < 0 then invalid start "invalid or truncated operand"

        match code with
        | ILOpCode.Switch ->
            while il.Offset < next do
                targets.Add(InstructionStream.Target next (il.ReadInt32()) il.Length) |> ignore
        | branch when branch.IsBranch() ->
            let delta = if InstructionSemantics.ShortBranch op then int (il.ReadSByte()) else il.ReadInt32()
            targets.Add(InstructionStream.Target next delta il.Length) |> ignore
        | _ when slots.HasValue ->
            let struct (arguments, locals) = slots.Value
            let operand =
                match next - il.Offset with
                | 1 -> uint16 (il.ReadByte())
                | 2 -> il.ReadUInt16()
                | _ -> 0us
            let index = InstructionStream.BadSlot (uint16 code) operand arguments locals
            if index >= 0 then
                let kind = if InstructionStream.IsArgument (uint16 code) then "argument" else "local"
                invalid start $"invalid {kind} {index}"
        | _ -> ()

        il.Offset <- next
        prefixed <- IlRules.Prefix op
        if IlOperands.FallsOffEnd next il.Length op then invalid start "instruction falls past end of method"

    if InstructionStream.MissingEnd il.Length prefixed then
        raise (BadImageFormatException "missing instruction at end of method")
    for target in targets do
        if not (InstructionStream.ValidTarget target starts.Length) || not starts[target] then
            raise (BadImageFormatException "branch target is outside the method or inside an instruction")
    targets

// Read counts only. Type resolution belongs to the signature decoder.
let ValidateBody (metadata: MetadataReader) (method: MethodDefinition) (body: MethodBodyBlock) =
    let mutable signature = metadata.GetBlobReader method.Signature
    let header = signature.ReadSignatureHeader()
    let instance = (method.Attributes &&& MethodAttributes.Static) = enum 0
    if not (IlOperands.SignatureMatches (header.Kind = SignatureKind.Method) header.IsInstance instance) then
        raise (BadImageFormatException "invalid method signature header")
    if header.IsGeneric then signature.ReadCompressedInteger() |> ignore
    let arguments = InstructionStream.ArgumentCount (signature.ReadCompressedInteger()) instance
    if arguments < 0 then raise (BadImageFormatException "invalid parameter count")
    let locals =
        if body.LocalSignature.IsNil then 0
        else
            let mutable local = metadata.GetBlobReader(metadata.GetStandaloneSignature(body.LocalSignature).Signature)
            if local.ReadSignatureHeader().Kind <> SignatureKind.LocalVariables then
                raise (BadImageFormatException "invalid local signature header")
            local.ReadCompressedInteger()
    BranchTargets (body.GetILReader()) (Nullable(struct (arguments, locals))) |> ignore
