using System;
using System.Linq;
using System.Numerics;

static class MemoryChecks
{
    public static void Run()
    {
        // Follow the lookup down to a leaf. The independent answer is
        // simply the index we asked for, including the last byte.
        for (int length = 1; length <= 256; length++)
        for (int index = 0; index < length; index++)
            CheckLookup(0, length, index);
        foreach (int length in new[] { 2, 3, 7, 256, int.MaxValue })
        {
            int start = int.MaxValue - length;
            CheckLookup(start, length, start);
            CheckLookup(start, length, start + length / 2);
            CheckLookup(start, length, int.MaxValue - 1);
        }

        foreach (ulong count in new[] { 0UL, 1UL, 1UL << 28, uint.MaxValue, 1UL << 32, ulong.MaxValue })
        foreach (int stride in new[] { -1, 0, 1, 2, 3, 4, 8, 16, 32 })
        {
            BigInteger expected = count <= uint.MaxValue && stride is 1 or 2 or 4 or 8 or 16
                ? (BigInteger)count * stride : -1;
            if (ByteRanges.KnownBytes(count, stride) != expected)
                throw new Exception($"Wrong byte count for {count} elements of size {stride}");
        }

        int limit = int.MaxValue / 8;
        int[] ends = [int.MinValue, -1, 0, 1, 7, 8, 9, 16, 32, 128, limit - 1, limit, limit + 1, int.MaxValue - 7, int.MaxValue];
        foreach (int start in ends)
            foreach (int bits in ends)
            {
                BigInteger width = (BigInteger)start * 8 + bits;
                int expected = start >= 0 && bits > 0 && width % 8 == 0 && width <= int.MaxValue ? (int)(width / 8) : -1;
                if (MemoryRanges.FieldEnd(start, bits) != expected)
                    throw new Exception($"Wrong field end at {start} for {bits} bits");
            }

        foreach (uint index in new uint[] { 0, 1, 2, 0x3fffffff, 0x40000000, int.MaxValue, uint.MaxValue })
            foreach (int stride in new[] { 1, 2, 4, 8, 16 })
                if (MemoryRanges.ByteOffset(index, stride) != (BigInteger)index * stride)
                    throw new Exception($"Wrong byte offset for {index} elements of size {stride}");

        ulong[] offsets = [0, 1, 2, 3, 4, 14, 15, 16, 17, 31, 32, uint.MaxValue, 1UL << 63,
            ulong.MaxValue - 16, ulong.MaxValue - 15, ulong.MaxValue - 4, ulong.MaxValue - 3,
            ulong.MaxValue - 2, ulong.MaxValue - 1, ulong.MaxValue];
        static ulong[] Bytes(ulong at, int size = 16) => Enumerable.Range(0, size).Select(i => unchecked(at + (ulong)i)).ToArray();
        int[] widths = [1, 4];
        bool[] flags = [false, true];
        foreach (ulong a in offsets)
            foreach (ulong b in offsets)
            {
                if (MemoryRanges.DecimalOverlap(a, b) != Bytes(a).Intersect(Bytes(b)).Any())
                    throw new Exception($"Wrong overlap between {a} and {b}");
                foreach (int sizeA in widths)
                foreach (int sizeB in widths)
                {
                    bool overlap = Bytes(a, sizeA).Intersect(Bytes(b, sizeB)).Any();
                    foreach (bool same in flags)
                    foreach (bool write in flags)
                    {
                        bool expected = !(same && write && overlap);
                        if (ScheduleReduction.Independent(same, write, a, sizeA, b, sizeB) != expected)
                            throw new Exception($"Wrong independence for {a}/{sizeA} and {b}/{sizeB}, same={same}, write={write}");
                        if (WorkerDispatch.Independent(1, same ? 1 : 2, write, false, a, sizeA, b, sizeB) != expected ||
                            WorkerDispatch.Independent(1, same ? 1 : 2, false, write, b, sizeB, a, sizeA) != expected)
                            throw new Exception($"Wrong dispatch for {a}/{sizeA} and {b}/{sizeB}, same={same}, write={write}");
                    }
                }
                foreach (ulong size in offsets)
                    if (MemoryRanges.FitsRegion(a, b, size) != ((BigInteger)a + b <= size))
                        throw new Exception($"Wrong bounds for {a} + {b} within {size}");
            }
        Console.WriteLine("ok   self memory ranges");
    }

    static void CheckLookup(int start, int length, int address)
    {
        while (length > 1)
        {
            int mid = ByteRanges.Middle(start, length);
            int child = address < mid ? mid - start : StorageLayout.RightHalf(start, length);
            if (child <= 0 || child >= length)
                throw new Exception($"Lookup did not shrink at {start} with length {length}");
            if (address >= mid) start = mid;
            length = child;
        }
        if (start != address)
            throw new Exception($"Lookup selected byte {start} instead of {address}");
    }
}
