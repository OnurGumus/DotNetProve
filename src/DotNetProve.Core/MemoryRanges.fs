module DotNetProve.Core.MemoryRanges

open System
open System.Diagnostics.Contracts
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// The layout and every extraction from it need an Int32 bit width.
[<Pure; NoCompilerInlining>]
let FieldEnd (start: int) (bits: int) =
    Contract.Ensures(int64 (Contract.Result<int>()) =
        (if start < 0 || bits <= 0 || bits % 8 <> 0 || 8L * int64 start + int64 bits > int64 Int32.MaxValue
         then -1L else int64 start + int64 bits / 8L))
    let bytes = bits / 8
    if start < 0 || bits <= 0 || bits &&& 7 <> 0 || start > Int32.MaxValue / 8 - bytes then -1
    else start + bytes

// Widen array lengths and indices before scaling, including decimal's 16-byte stride.
[<Pure; NoCompilerInlining>]
let ByteOffset (index: uint32) stride =
    Contract.Requires(stride = 1 || stride = 2 || stride = 4 || stride = 8 || stride = 16)
    Contract.Ensures(Contract.Result<uint64>() =
        (match stride with
         | 1 -> uint64 index
         | 2 -> uint64 index <<< 1
         | 4 -> uint64 index <<< 2
         | 8 -> uint64 index <<< 3
         | _ -> uint64 index <<< 4))
    uint64 index * uint64 (uint32 stride)

[<Pure; NoCompilerInlining>]
let FitsRegion (start: uint64) (bytes: uint64) (size: uint64) =
    Contract.Ensures(Contract.Result<bool>() = (start + bytes >= start && start + bytes <= size))
    bytes <= size && start <= size - bytes

// Decimal stores span 16 consecutive addresses. SMT addresses wrap modulo 2^64.
[<Pure>]
let DecimalOverlap (a: uint64) (b: uint64) =
    Contract.Ensures(Contract.Result<bool>() =
        ((if a >= b then a - b else b - a) <= 15UL ||
         (if a >= b then a - b else b - a) > UInt64.MaxValue - 15UL))
    a - b < 16UL || b - a < 16UL
