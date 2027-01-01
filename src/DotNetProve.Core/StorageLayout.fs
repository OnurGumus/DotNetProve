module DotNetProve.Core.StorageLayout

open System
open System.Diagnostics.Contracts
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// Reference rows use a separate byte to record whether the element exists.
[<Pure>]
let RowBytes size valueType =
    Contract.Ensures(int64 (Contract.Result<int>()) =
        (if size < 0 || size > Int32.MaxValue / 8 || not valueType && size = Int32.MaxValue / 8 then -1L
         elif valueType then int64 size
         else int64 size + 1L))
    if not valueType then MemoryRanges.FieldEnd size 8
    elif uint32 size <= uint32 Int32.MaxValue / 8u then size
    else -1

[<Pure; NoCompilerInlining>]
let ReferenceBytes width =
    Contract.Requires(width = 16 || width = 32 || width = 64)
    Contract.Ensures(Contract.Result<int>() = (if width = 16 then 2 elif width = 32 then 4 else 8))
    StorageLimits.StorageBytes 0 true width

// Strings and class rows occupy one target pointer regardless of their symbolic IDs.
[<Pure>]
let SequenceStride width kind inlineBytes =
    Contract.Requires(width = 16 || width = 32 || width = 64)
    Contract.Requires(kind = 's' || kind = 't' || kind = 'r')
    Contract.Ensures(if kind = 's' then Contract.Result<int>() = inlineBytes
                     else int64 (Contract.Result<int>()) * 8L = int64 width)
    match kind with
    | 't' | 'r' -> ReferenceBytes width
    | _ -> inlineBytes

// Check the physical payload before using it. Keeping it as an input lets
// the minimum and the division refer to the same value for every stride.
[<Pure; NoCompilerInlining>]
let internal ArrayCapacityForPayload width zeroCore (count: uint64) stride (payload: uint64) =
    Contract.Requires(width = 16 || width = 32 || width = 64)
    Contract.Requires(stride > 0)
    Contract.Requires((payload = (if width = 64 then UInt64.MaxValue elif width = 16 then uint64 UInt16.MaxValue
                                  elif zeroCore then uint64 UInt32.MaxValue else uint64 UInt32.MaxValue - 12UL)))
    Contract.Ensures(Contract.Result<uint64>() =
        (if width = 64 then count else Math.Min(count, payload / uint64 stride)))
    StorageLimits.ElementLimit width count payload stride

[<Pure>]
let ArrayLimit width zeroCore (count: uint64) stride =
    Contract.Requires(width = 16 || width = 32 || width = 64)
    Contract.Requires(stride > 0)
    Contract.Ensures(Contract.Result<uint64>() <= count)
    Contract.Ensures(width <> 64 || Contract.Result<uint64>() = count)
    // A smaller bound could hide a legal reference array.
    Contract.Ensures(width = 64 || stride <> width / 8 ||
        Contract.Result<uint64>() = (if width = 16 then Math.Min(count, 32767UL)
                                     elif zeroCore then Math.Min(count, 1073741823UL)
                                     else Math.Min(count, 1073741820UL)))
    ArrayCapacityForPayload width zeroCore count stride (StorageLimits.MaxPayload width zeroCore)

[<Pure>]
let TrackAllocation width empty =
    Contract.Ensures(not (Contract.Result<bool>()) = (empty || width = 64))
    width <> 64 && not empty

[<Pure>]
let SharedEmpty share known (length: uint64) =
    Contract.Ensures(not (Contract.Result<bool>()) = (not share || known && length > 0UL))
    share && (not known || length = 0UL)

[<Pure>]
let TrackUse count impossible tracked =
    Contract.Ensures(not (Contract.Result<bool>()) = (count <= 1 || impossible || not tracked))
    count >= 2 && tracked && not impossible

[<Pure>]
let LaterAllocation (id: int) (used: int) alreadySeen =
    Contract.Ensures(not (Contract.Result<bool>()) = (id <= used || alreadySeen))
    not alreadySeen && used < id

[<Pure; NoCompilerInlining>]
let GrowthCheck width zeroCore =
    Contract.Ensures(not (Contract.Result<bool>()) = (zeroCore || width <> 32))
    width = 32 && not zeroCore

// The caller already checks count < maximum. A smaller limit is the last
// count for which the old and replacement buffers fit together.
[<Pure>]
let InputGrowthLimit width zeroCore stride (maximum: uint64) =
    Contract.Requires(stride > 0 && maximum <= uint64 Int32.MaxValue)
    Contract.Ensures(Contract.Result<uint64>() <= maximum)
    Contract.Ensures(width = 32 && not zeroCore || Contract.Result<uint64>() = maximum)
    Contract.Ensures(width <> 32 || zeroCore ||
        Contract.Result<uint64>() + Math.Min(2UL * Contract.Result<uint64>(), maximum) <= uint64 (4294967271u / uint32 stride))
    Contract.Ensures(width <> 32 || zeroCore || Contract.Result<uint64>() = maximum ||
        uint64 (4294967271u / uint32 stride) <
            Contract.Result<uint64>() + 1UL + Math.Min(2UL * (Contract.Result<uint64>() + 1UL), maximum))
    if GrowthCheck width zeroCore then Math.Min(maximum, StorageLimits.GrowthCount stride maximum)
    else maximum

[<Pure>]
let CopyFits (count: uint64) stride size =
    Contract.Ensures(Contract.Result<bool>() =
        (size > 0 && count <= uint64 UInt32.MaxValue &&
         (stride = 1 || stride = 2 || stride = 4 || stride = 8 || stride = 16) && count * uint64 stride = uint64 size))
    size > 0 && ByteRanges.FitsOffset count stride && ByteRanges.ScaledBytes count stride = uint64 size

[<Pure>]
let SameSpan sameRegion sameOffset sameLength =
    Contract.Ensures(not (Contract.Result<bool>()) = (not sameRegion || not sameLength || not sameOffset))
    sameRegion && sameOffset && sameLength

[<Pure>]
let ArrayCopyElement scalar structure bits bytes =
    Contract.Requires(bits >= 0 && bits % 8 = 0)
    Contract.Ensures(Contract.Result<bool>() = (scalar && not structure && int64 bytes * 8L = int64 bits))
    scalar && not structure && bits / 8 = bytes
