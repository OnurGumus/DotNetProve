// Arithmetic behind the recognized copy and allocation IL. The widths
// here are target widths, independent of the machine running these checks.
static unsafe class CopySizeLaws
{
    // The method table stores an unsigned 16-bit component size. Include
    // the compact core, which has no separate Array.MaxLength test.
    [Prove]
    static bool ArrayTotal(uint header, int length, ushort component)
    {
        if (length < 0) return true;
        ulong payload = (ulong)(uint)length * component;
        ulong total = header + payload;
        return payload < (1UL << 47) && total >= payload && total < (1UL << 48);
    }

    [Prove]
    static bool ArrayLimit(uint header, ulong payload)
    {
        // ArrayTotal establishes this bound for every legal length and
        // component size. Include every intermediate payload in that range.
        if (payload >= (1UL << 47)) return true;
        ulong total = header + payload;
        // Compare the 32-bit rejection test against the space left after
        // the header. An accepted size can also round up to eight bytes.
        bool fits = sizeof(nuint) == 8 || total <= 0x7fffffff;
        bool room = sizeof(nuint) == 8 || (header <= 0x7fffffff && payload <= 0x7fffffffU - header);
        if (fits != room) return false;
        if (!fits) return true;
        nuint rounded = ((nuint)total + 7) & ~(nuint)7;
        return rounded >= total && rounded - total <= 7;
    }

    [Prove]
    static bool ArrayCopy(uint header, int length, ushort component)
    {
        nuint word = (nuint)sizeof(nuint);
        if (length < 0 || component == 0 || header < 2 * word + 4) return true;
        ulong total = header + (ulong)(uint)length * component;
        // RuntimeExports.ArraySize stops here before converting to nuint.
        if (word == 4 && total > 0x7fffffff) return true;
        nuint size = header + (nuint)(uint)length * component;
        nuint bytes = size - 2 * word;
        // The copy starts after the method table and includes the length.
        return (ulong)size == total && bytes >= 4 && word + bytes == size - word;
    }

    // Exclude invalid layouts. An ordinary copy skips both header words.
    // A trace extends the object past its normal end by 33 words.
    [Prove]
    static bool ObjectCopy(uint header, bool traced)
    {
        nuint word = (nuint)sizeof(nuint);
        if (header < 2 * word) return true;
        nuint extra = traced ? 33 * word : 0;
        if (header > ~(nuint)0 - extra) return true;
        nuint allocation = header + extra;
        nuint bytes = allocation != header ? allocation - word : header - 2 * word;
        return allocation >= header && bytes <= allocation - word &&
            word + bytes == (traced ? allocation : allocation - word);
    }

    // On 32-bit cores RhpNewFastMisalign adds the padding as a uint
    // before conversion. Both possible allocator alignments must fit.
    [Prove]
    static bool BoxedCopy(uint header, bool shift)
    {
        if (header < 8 || header > 0xfffffffbU) return true;
        nuint allocation = header + 4U;
        nuint offset = shift ? (nuint)4 : 0;
        nuint bytes = header - 8U;
        return allocation >= header && offset + 4 + bytes <= allocation;
    }

    // GraphCopy.Grow doubles capacity, with separate key and value halves.
    // The old block passed NativeMemory's signed size limit. Even if the
    // next allocation would be refused, its byte count must not wrap.
    [Prove]
    static bool TableBytes(nuint oldCapacity, nuint newSlot)
    {
        nuint word = (nuint)sizeof(nuint);
        nuint max = ~(nuint)0 >> 1;
        if (oldCapacity < 64 || oldCapacity > max / (2 * word)) return true;
        nuint mask = oldCapacity * 2 - 1;
        nuint allocation = 2 * (mask + 1) * word;
        if (allocation / (4 * word) != oldCapacity) return false;
        if ((allocation > max) != (oldCapacity > max / (4 * word))) return false;
        if (newSlot > mask) return true;
        nuint end = (mask + 1 + newSlot) * word + word;
        return end > newSlot * word && end <= allocation;
    }

    [Prove]
    static bool PendingBytes(nuint capacity)
    {
        nuint word = (nuint)sizeof(nuint);
        nuint max = ~(nuint)0 >> 1;
        if (capacity > max / word) return true;
        nuint next = capacity == 0 ? 16 : 2 * capacity;
        nuint allocation = next * word;
        if ((allocation > max) != (capacity > max / (2 * word))) return false;
        return allocation / word == next && capacity * word + word <= allocation;
    }

    // Negative control: omit the existing block's signed size limit.
    // This capacity cannot come from a successful SDK allocation.
    [ProveFails("returns false")]
    static bool WrongByteGuard()
    {
        nuint word = (nuint)sizeof(nuint);
        nuint capacity = (~(nuint)0 / (4 * word)) + 1;
        nuint bytes = 4 * capacity * word;
        return bytes > (~(nuint)0 >> 1) || bytes / word == capacity * 4;
    }
}
