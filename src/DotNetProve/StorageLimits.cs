using System;
using System.Diagnostics.Contracts;

[Pure]
static class StorageLimits
{
    const uint ArrayHeader32 = 12;
    public const ulong MaxStringLength = 0x3FFFFFDF; // .NET's longest string, in chars.

    // The physical width of a reference is independent of its symbolic ID.
    public static int StorageBytes(int valueBytes, bool reference, int nativeWidth)
    {
        Contract.Requires(nativeWidth == 16 || nativeWidth == 32 || nativeWidth == 64);
        Contract.Ensures(reference ? Contract.Result<int>() * 8L == nativeWidth : Contract.Result<int>() == valueBytes);
        return reference ? nativeWidth / 8 : valueBytes;
    }

    public static ulong HeaderBytes(int width, bool zeroCore)
    {
        Contract.Requires(width == 16 || width == 32 || width == 64);
        Contract.Ensures(Contract.Result<ulong>() == (zeroCore || width != 32 ? 0UL : 3UL * 4));
        return width == 32 && !zeroCore ? ArrayHeader32 : 0;
    }

    public static ulong PayloadBytes(ulong limit, ulong header)
    {
        Contract.Requires(header <= limit);
        Contract.Ensures(Contract.Result<ulong>() <= limit);
        Contract.Ensures(Contract.Result<ulong>() + header == limit);
        return limit - header;
    }

    // Intersect the CLR count bound and the addressable payload. At 64
    // bits even the largest supported stride fits for every Int32 length.
    public static ulong ElementLimit(int width, ulong count, ulong payload, int stride)
    {
        Contract.Requires(width == 16 || width == 32 || width == 64);
        Contract.Requires(stride > 0);
        Contract.Ensures(Contract.Result<ulong>() <= count);
        Contract.Ensures(width == 64 ? Contract.Result<ulong>() == count :
            Contract.Result<ulong>() <= payload / (ulong)stride &&
            (Contract.Result<ulong>() == count || Contract.Result<ulong>() == payload / (ulong)stride));
        return width < 64 ? Math.Min(count, payload / (ulong)stride) : count;
    }

    public static ulong StringLimit(int width, ulong count)
    {
        Contract.Requires(width == 16 || width == 32 || width == 64);
        Contract.Requires(count <= int.MaxValue);
        Contract.Ensures(Contract.Result<ulong>() == (width == 16 && count > (ulong)short.MaxValue ? (ulong)short.MaxValue : count));
        return width < 64 ? Math.Min(count, (1UL << (width - 1)) - 1) : count;
    }

    // n + min(2n, max) fits iff 3n or n + max fits. The boundary
    // must fit with both buffers live, and the very next count must fail.
    public static ulong GrowthLimit(ulong room, ulong max)
    {
        Contract.Requires(room <= uint.MaxValue && max <= int.MaxValue);
        Contract.Ensures(Contract.Result<ulong>() <= room);
        Contract.Ensures(Contract.Result<ulong>() + Math.Min(2 * Contract.Result<ulong>(), max) <= room);
        Contract.Ensures(Contract.Result<ulong>() + 1 + Math.Min(2 * (Contract.Result<ulong>() + 1), max) > room);
        return Math.Max(room / 3, room >= max ? room - max : 0);
    }

    public static ulong MaxPayload(int width, bool zeroCore)
    {
        Contract.Requires(width == 16 || width == 32 || width == 64);
        Contract.Ensures(Contract.Result<ulong>() == (width == 16 ? 65535UL : width == 64 ? ulong.MaxValue : zeroCore ? uint.MaxValue : 4294967283UL));
        return PayloadBytes(ConstantBits.Mask(width), HeaderBytes(width, zeroCore));
    }

    // A growing list has two arrays live at once on the 32-bit CLR.
    public static uint BufferRoom(int stride)
    {
        Contract.Requires(stride > 0);
        Contract.Ensures(Contract.Result<uint>() == 4294967271U / (uint)stride);
        return (uint.MaxValue - 2 * ArrayHeader32) / (uint)stride;
    }

    public static ulong GrowthCount(int stride, ulong maximum)
    {
        Contract.Requires(stride > 0);
        Contract.Requires(maximum <= int.MaxValue);
        // The two sums below can wrap. Bound the count itself as well.
        Contract.Ensures(Contract.Result<ulong>() <= 4294967271U / (uint)stride);
        Contract.Ensures(Contract.Result<ulong>() + Math.Min(2 * Contract.Result<ulong>(), maximum) <= 4294967271U / (uint)stride);
        Contract.Ensures(Contract.Result<ulong>() + 1 + Math.Min(2 * (Contract.Result<ulong>() + 1), maximum) > 4294967271U / (uint)stride);
        return GrowthLimit(BufferRoom(stride), maximum);
    }

    public static ulong ConcatLimit(int width)
    {
        Contract.Requires(width == 16 || width == 32 || width == 64);
        Contract.Ensures(Contract.Result<ulong>() == (width == 16 ? 32767UL : 1073741791UL));
        return StringLimit(width, MaxStringLength);
    }
}
