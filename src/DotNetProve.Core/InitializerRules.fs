module DotNetProve.Core.InitializerRules

open System
open System.Diagnostics.Contracts
open System.Reflection
open System.Reflection.Metadata
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// Check CLI metadata encodings independently of the reflection enums.
[<Pure>]
let DataField flags fsharp =
    Contract.Ensures(Contract.Result<bool>() = (flags = 0x133 || fsharp && flags = 0x113))
    let data = FieldAttributes.Assembly ||| FieldAttributes.Static ||| FieldAttributes.HasFieldRVA
    flags = int (data ||| FieldAttributes.InitOnly) || fsharp && flags = int data

[<Pure; NoCompilerInlining>]
let StaticStorage flags arity =
    Contract.Ensures(Contract.Result<bool>() =
        (arity = 0 && flags &&& 0x10 <> 0 && flags &&& 0x40 = 0))
    let mask = FieldAttributes.Static ||| FieldAttributes.Literal
    arity = 0 && flags &&& int mask = int FieldAttributes.Static

[<Pure; NoCompilerInlining>]
let BlobLayout flags =
    Contract.Ensures(Contract.Result<bool>() = (flags = 0x115 || flags = 0x100115))
    let storage = TypeAttributes.NestedAssembly ||| TypeAttributes.ExplicitLayout ||| TypeAttributes.Sealed
    flags &&& ~~~(int TypeAttributes.BeforeFieldInit) = int storage

[<Pure>]
let IntegerBytes (code: byte) remaining =
    Contract.Ensures(Contract.Result<int>() =
        (if remaining <> 0 then 0 elif code = 6uy then 2 elif code = 8uy then 4 elif code = 10uy then 8 else 0))
    match remaining, LanguagePrimitives.EnumOfValue<byte, SignatureTypeCode> code with
    | 0, SignatureTypeCode.Int16 -> 2
    | 0, SignatureTypeCode.Int32 -> 4
    | 0, SignatureTypeCode.Int64 -> 8
    | _ -> 0

[<Pure>]
let PackedSize packing (size: int) =
    Contract.Ensures(Contract.Result<int>() =
        (if packing >= 0 && packing <= 128 && packing &&& (packing - 1) = 0 then size else 0))
    match packing with
    | 0 | 1 | 2 | 4 | 8 | 16 | 32 | 64 | 128 -> size
    | _ -> 0

[<Pure; NoCompilerInlining>]
let FitsSection (rva: int) (start: int) (rawBytes: int) (available: int) (size: int) =
    Contract.Requires(size > 0)
    Contract.Ensures(Contract.Result<bool>() =
        (rva >= start && size <= available && int64 rva + int64 size <= int64 start + int64 rawBytes))
    size <= available && rva >= start && rawBytes >= 0 &&
        MemoryRanges.FitsRegion (uint64 (int64 rva - int64 start)) (uint64 size) (uint64 rawBytes)

// Keep both recursive byte lookups nonempty and strictly smaller.
[<Pure; NoCompilerInlining>]
let Split start length =
    Contract.Requires(start >= 0 && length >= 2 && int64 start + int64 length <= int64 Int32.MaxValue)
    Contract.Ensures(start < Contract.Result<int>() && Contract.Result<int>() < start + length)
    Contract.Ensures(2L * int64 (Contract.Result<int>() - start) <= int64 length &&
                     2L * int64 (Contract.Result<int>() - start) >= int64 length - 1L)
    start + length / 2
