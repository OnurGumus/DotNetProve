module DotNetProve.Core.ByteRanges

open System
open System.Diagnostics.Contracts
open System.Reflection
open System.Reflection.Metadata.Ecma335
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

[<Pure>]
let InitializerToken (field: int) (call: int) =
    Contract.Ensures(Contract.Result<bool>() = (uint32 field >>> 24 = 4u && uint32 call >>> 24 = 10u))
    field >>> 24 = int TableIndex.Field && call >>> 24 = int TableIndex.MemberRef

[<Pure>]
let CanRead (rva: int) (section: int) (raw: int) (available: int) (size: int) =
    Contract.Ensures(Contract.Result<bool>() =
        (size > 0 && rva >= section && size <= available && int64 rva + int64 size <= int64 section + int64 raw))
    size > 0 && InitializerRules.FitsSection rva section raw available size

[<Pure>]
let StaticData flags arity writable =
    Contract.Ensures(Contract.Result<bool>() =
        (arity = 0 && flags &&& 0x50 = 0x10 && (not writable || flags &&& 0x20 <> 0)))
    InitializerRules.StaticStorage flags arity && (flags &&& int FieldAttributes.InitOnly <> 0 || not writable)

[<Pure>]
let Blob flags nested attributes interfaces overrides fields methods parameters =
    Contract.Ensures(Contract.Result<bool>() =
        ((flags = 0x115 || flags = 0x100115) && nested && attributes = 0 && interfaces = 0 &&
         overrides = 0 && fields = 0 && methods = 0 && parameters = 0))
    nested && InitializerRules.BlobLayout flags &&
        (attributes ||| interfaces ||| overrides ||| fields ||| methods ||| parameters) = 0

[<Pure; NoCompilerInlining>]
let RightHalf start length =
    Contract.Requires(start >= 0 && length >= 2 && int64 start + int64 length <= int64 Int32.MaxValue)
    Contract.Ensures(Contract.Result<int>() > 0 && Contract.Result<int>() < length)
    Contract.Ensures(2L * int64 (Contract.Result<int>()) = int64 length ||
                     2L * int64 (Contract.Result<int>()) = int64 length + 1L)
    start + length - InitializerRules.Split start length

// The right branch must start exactly where the left branch ends.
[<Pure>]
let Middle start length =
    Contract.Requires(start >= 0 && length >= 2 && int64 start + int64 length <= int64 Int32.MaxValue)
    Contract.Ensures(Contract.Result<int>() > start && int64 (Contract.Result<int>()) < int64 start + int64 length)
    Contract.Ensures(Contract.Result<int>() = start + length / 2)
    Contract.Ensures(int64 (Contract.Result<int>()) + int64 (RightHalf start length) = int64 start + int64 length)
    InitializerRules.Split start length

[<Pure; NoCompilerInlining>]
let FitsOffset (count: uint64) stride =
    Contract.Ensures(Contract.Result<bool>() =
        (count < 4294967296UL && stride > 0 && stride <= 16 && stride &&& (stride - 1) = 0))
    match stride with
    | 1 | 2 | 4 | 8 | 16 -> count <= uint64 UInt32.MaxValue
    | _ -> false

[<Pure; NoCompilerInlining>]
let ScaledBytes count stride =
    Contract.Requires(FitsOffset count stride)
    Contract.Ensures(Contract.Result<uint64>() = count * uint64 stride)
    Contract.Ensures(Contract.Result<uint64>() < (1UL <<< 36))
    MemoryRanges.ByteOffset (uint32 count) stride

// A negative result leaves the product symbolic.
[<Pure>]
let KnownBytes (count: uint64) stride =
    Contract.Ensures((Contract.Result<int64>() = -1L) =
        (count > uint64 UInt32.MaxValue || stride <> 1 && stride <> 2 && stride <> 4 && stride <> 8 && stride <> 16))
    Contract.Ensures(Contract.Result<int64>() = -1L ||
        Contract.Result<int64>() >= 0L && Contract.Result<int64>() < (1L <<< 36) &&
        uint64 (Contract.Result<int64>()) = count * uint64 stride)
    if FitsOffset count stride then int64 (ScaledBytes count stride) else -1L

[<Pure>]
let InBounds (offset: uint64) bytes (size: uint64) =
    Contract.Ensures(Contract.Result<bool>() =
        (bytes >= 0 && uint64 bytes <= size && offset <= size - uint64 bytes))
    bytes >= 0 && MemoryRanges.FitsRegion offset (uint64 bytes) size

[<Pure; NoCompilerInlining>]
let Bits bytes =
    Contract.Requires(bytes >= 0 && bytes <= Int32.MaxValue / 8)
    Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() / 8 = bytes && Contract.Result<int>() &&& 7 = 0)
    bytes <<< 3

[<Pure; NoCompilerInlining>]
let ByteHigh index =
    Contract.Requires(index >= 0 && index < Int32.MaxValue / 8)
    Contract.Ensures(int64 (Contract.Result<int>()) = 8L * int64 index + 7L)
    MachineRules.FieldHigh index 8

// Each eight-bit slice lies between the current and the next byte boundary.
[<Pure>]
let ByteLow index =
    Contract.Requires(index >= 0 && index < Int32.MaxValue / 8)
    Contract.Ensures(int64 (Contract.Result<int>()) = int64 index * 8L)
    Contract.Ensures(int64 (Contract.Result<int>()) + 7L = int64 (ByteHigh index))
    Contract.Ensures(Contract.Result<int>() >= 0 && int64 (Contract.Result<int>()) + 8L <= int64 Int32.MaxValue)
    Bits index
