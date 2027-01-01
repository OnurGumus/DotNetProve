module DotNetProve.Core.TextMemory

open System
open System.Diagnostics.Contracts
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// UTF-16 offsets count bytes from the low byte of the first code unit.
[<Pure; NoCompilerInlining>]
let Bytes chars =
    Contract.Requires(chars >= 0)
    Contract.Ensures(Contract.Result<uint64>() = uint64 chars + uint64 chars &&
                     Contract.Result<uint64>() <= uint64 UInt32.MaxValue)
    MemoryRanges.ByteOffset (uint32 chars) 2

[<Pure>]
let Offset index high =
    Contract.Requires(index >= 0)
    Contract.Ensures(Contract.Result<uint32>() / 2u = uint32 index && (Contract.Result<uint32>() &&& 1u <> 0u) = high)
    uint32 (Bytes index) + (if high then 1u else 0u)

[<Pure>]
let Octet (code: char) high =
    Contract.Ensures(int (Contract.Result<byte>()) = (if high then int code / 256 else int code % 256))
    if high then byte (int code >>> 8) else byte code

[<Pure>]
let Decode (low: byte) (high: byte) =
    Contract.Ensures(int (Contract.Result<char>()) &&& 255 = int low && int (Contract.Result<char>()) / 256 = int high)
    char (int low ||| (int high <<< 8))

// Longer constructed strings keep their length without enumerating bytes.
[<Pure>]
let StoredBytes (length: uint64) =
    Contract.Ensures(if length > 64UL then Contract.Result<uint64>() = 0UL
                     else Contract.Result<uint64>() = length + length)
    Contract.Ensures(Contract.Result<uint64>() <= 128UL)
    if length <= 64UL then Bytes (int length) else 0UL

[<Pure>]
let Prefix length budget =
    Contract.Requires(length >= 0 && budget >= 0)
    Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= length && Contract.Result<int>() <= budget)
    Contract.Ensures(Contract.Result<int>() = length || Contract.Result<int>() = budget)
    Math.Min(length, budget)

[<Pure>]
let UserString token =
    Contract.Ensures(uint32 (Contract.Result<int>()) <= 0xffffffu &&
                     (Contract.Result<int>() ||| (token &&& ~~~0xffffff)) = token)
    token &&& 0xffffff

[<Pure>]
let DisplayBytes count stride =
    Contract.Requires(count >= 0 && stride >= 0)
    Contract.Ensures(Contract.Result<int64>() = int64 stride * int64 count && Contract.Result<int64>() >= 0L)
    int64 count * int64 stride
