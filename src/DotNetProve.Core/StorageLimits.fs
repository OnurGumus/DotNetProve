module DotNetProve.Core.StorageLimits

open System
open System.Diagnostics.Contracts
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

[<Literal>]
let private ArrayHeader32 = 12u

// .NET's longest string, in characters.
[<Literal>]
let MaxStringLength = 0x3FFFFFDFUL

// A reference's physical width is independent of its symbolic ID.
[<Pure; NoCompilerInlining>]
let StorageBytes valueBytes reference nativeWidth =
    Contract.Requires(nativeWidth = 16 || nativeWidth = 32 || nativeWidth = 64)
    Contract.Ensures(if reference then int64 (Contract.Result<int>()) * 8L = int64 nativeWidth
                     else Contract.Result<int>() = valueBytes)
    if reference then nativeWidth / 8 else valueBytes

[<Pure; NoCompilerInlining>]
let HeaderBytes width zeroCore =
    Contract.Requires(width = 16 || width = 32 || width = 64)
    Contract.Ensures(Contract.Result<uint64>() = (if zeroCore || width <> 32 then 0UL else 3UL * 4UL))
    if width = 32 && not zeroCore then uint64 ArrayHeader32 else 0UL

[<Pure; NoCompilerInlining>]
let PayloadBytes (limit: uint64) (header: uint64) =
    Contract.Requires(header <= limit)
    Contract.Ensures(Contract.Result<uint64>() <= limit)
    Contract.Ensures(Contract.Result<uint64>() + header = limit)
    limit - header

[<Pure; NoCompilerInlining>]
let MaxPayload width zeroCore =
    Contract.Requires(width = 16 || width = 32 || width = 64)
    Contract.Ensures(Contract.Result<uint64>() =
        (if width = 16 then 65535UL elif width = 64 then UInt64.MaxValue
         elif zeroCore then uint64 UInt32.MaxValue else 4294967283UL))
    PayloadBytes (QueryRules.wordMask width) (HeaderBytes width zeroCore)

// At 64 bits even the largest supported stride fits for every Int32 length.
[<Pure; NoCompilerInlining>]
let ElementLimit width (count: uint64) (payload: uint64) stride =
    Contract.Requires(width = 16 || width = 32 || width = 64)
    Contract.Requires(stride > 0)
    Contract.Ensures(Contract.Result<uint64>() <= count)
    Contract.Ensures(if width = 64 then Contract.Result<uint64>() = count
                     else Contract.Result<uint64>() <= payload / uint64 stride &&
                          (Contract.Result<uint64>() = count || Contract.Result<uint64>() = payload / uint64 stride))
    if width < 64 then Math.Min(count, payload / uint64 stride) else count

[<Pure; NoCompilerInlining>]
let StringLimit width (count: uint64) =
    Contract.Requires(width = 16 || width = 32 || width = 64)
    Contract.Requires(count <= uint64 Int32.MaxValue)
    Contract.Ensures(Contract.Result<uint64>() =
        (if width = 16 && count > uint64 Int16.MaxValue then uint64 Int16.MaxValue else count))
    if width < 64 then Math.Min(count, (1UL <<< (width - 1)) - 1UL) else count

[<Pure>]
let ConcatLimit width =
    Contract.Requires(width = 16 || width = 32 || width = 64)
    Contract.Ensures(Contract.Result<uint64>() = (if width = 16 then 32767UL else 1073741791UL))
    StringLimit width MaxStringLength

// Both arrays are live while a list grows on the 32-bit CLR.
[<Pure; NoCompilerInlining>]
let BufferRoom stride =
    Contract.Requires(stride > 0)
    Contract.Ensures(Contract.Result<uint32>() = 4294967271u / uint32 stride)
    (UInt32.MaxValue - 2u * ArrayHeader32) / uint32 stride

// n + min(2n, maximum) fits iff 3n or n + maximum fits.
// The next count must fail even when the new buffer has reached its cap.
[<Pure; NoCompilerInlining>]
let GrowthLimit (room: uint64) (maximum: uint64) =
    Contract.Requires(room <= uint64 UInt32.MaxValue && maximum <= uint64 Int32.MaxValue)
    Contract.Ensures(Contract.Result<uint64>() <= room)
    Contract.Ensures(Contract.Result<uint64>() + Math.Min(2UL * Contract.Result<uint64>(), maximum) <= room)
    Contract.Ensures(Contract.Result<uint64>() + 1UL + Math.Min(2UL * (Contract.Result<uint64>() + 1UL), maximum) > room)
    Math.Max(room / 3UL, if room >= maximum then room - maximum else 0UL)

[<Pure; NoCompilerInlining>]
let GrowthCount stride (maximum: uint64) =
    Contract.Requires(stride > 0)
    Contract.Requires(maximum <= uint64 Int32.MaxValue)
    // The two sums can wrap, so bound the count itself as well.
    Contract.Ensures(Contract.Result<uint64>() <= uint64 (4294967271u / uint32 stride))
    Contract.Ensures(
        Contract.Result<uint64>() + Math.Min(2UL * Contract.Result<uint64>(), maximum) <= uint64 (4294967271u / uint32 stride))
    Contract.Ensures(
        uint64 (4294967271u / uint32 stride) <
            Contract.Result<uint64>() + 1UL + Math.Min(2UL * (Contract.Result<uint64>() + 1UL), maximum))
    GrowthLimit (uint64 (BufferRoom stride)) maximum
