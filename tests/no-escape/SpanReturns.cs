using System;

public static class SpanReturns
{
    [return: BorrowedMutFrom(nameof(data))]
    public static Span<int> Header([BorrowedMut] int[] data) => data.AsSpan(0, 2);

    [return: BorrowedMutFrom(nameof(data))]
    static Span<int> PacketPayload([BorrowedMut] int[] data) => new Span<int>(data, 2, 2);

    [return: BorrowedFrom(nameof(data))]
    static ReadOnlySpan<int> ReadHeader([Borrowed] int[] data) => new ReadOnlySpan<int>(data, 0, 2);

    [return: BorrowedFrom(nameof(data))]
    static ReadOnlySpan<int> ReadConverted([Borrowed] int[] data) => data.AsSpan(0, 2);

    static int ConvertedConflict([Owned] int[] data)
    {
        var view = ReadConverted(data);
        data[0] = 4;
        return view[0];
    }

    [return: BorrowedMutFrom(nameof(data))]
    static Span<int> FullPacket([BorrowedMut] int[] data) => data.AsSpan();

    [return: BorrowedMutFrom(nameof(data))]
    static Span<int> ImplicitPacket([BorrowedMut] int[] data) => data;

    [return: BorrowedFrom(nameof(data))]
    static ReadOnlySpan<int> ReadPacket([Borrowed] int[] data) => data;

    [return: BorrowedFrom(nameof(data))]
    static ReadOnlySpan<int> ReadPacketCtor([Borrowed] int[] data) => new ReadOnlySpan<int>(data);

    [return: BorrowedMutFrom(nameof(data))]
    static Span<int> PacketTail([BorrowedMut] int[] data) => data.AsSpan(1);

    static int ReadLocalPacket([Borrowed] int[] data)
    {
        var view = new ReadOnlySpan<int>(data);
        return view[0];
    }

    static int StaleFullPacket([Owned] int[] data)
    {
        var view = FullPacket(data);
        data[42] = 1;
        return view[0];
    }

    static int StaleReadPacket([Owned] int[] data)
    {
        var view = ReadPacket(data);
        SendPacket(data);
        return view[0];
    }

    static void SendPacket([Owned] int[] data) { }

    static int EditPacket([Owned] int[] data)
    {
        var header = Header(data);
        var payload = PacketPayload(data);
        header[0] = 7;
        payload[0] = 3;
        return header[0] + payload[0];
    }

    static int PacketAfterSend([Owned] int[] data)
    {
        var header = Header(data);
        SendPacket(data);
        return header[0];
    }

    static int PacketLastRead([Owned] int[] data)
    {
        var header = Header(data);
        int word = header[0];
        SendPacket(data);
        return word;
    }

    static int PacketOverlap([Owned] int[] data)
    {
        var first = Header(data);
        var second = Header(data);
        second[0] = 3;
        return first[0];
    }

    static int PacketAlias([Owned] int[] data)
    {
        var alias = data;
        var first = ReadHeader(data);
        alias[1] = 3;
        return first[0];
    }

    static int PacketOutsideRange([Owned] int[] data)
    {
        var first = ReadHeader(data);
        var rest = PacketPayload(data);
        rest[0] = 3;
        return first[0];
    }

    static int TwoHeaders([Owned] int[] a, [Owned] int[] b)
    {
        var first = Header(a);
        var second = Header(b);
        first[0] = 3;
        return second[0];
    }

    [return: BorrowedMutFrom(nameof(data))]
    static Span<int> ForwardHeader([BorrowedMut] int[] data) => Header(data);

    static int NestedSpan([Owned] int[] data)
    {
        var view = ForwardHeader(data);
        data[2] = 1;
        return view[0];
    }

    static int NestedSpanConflict([Owned] int[] data)
    {
        var view = ForwardHeader(data);
        data[1] = 1;
        return view[0];
    }

    [return: BorrowedMutFrom(nameof(data))]
    static Span<int> UpdateThenSlice([BorrowedMut] int[] data)
    {
        data[0] = 42;
        return data.AsSpan(2, 2);
    }

    static int HiddenWrite([Owned] int[] data)
    {
        var before = ReadHeader(data);
        var next = UpdateThenSlice(data);
        return before[0] + next[0];
    }

    [return: BorrowedMutFrom(nameof(data))]
    static Span<int> ChooseSlice([BorrowedMut] int[] data, bool flag)
        => flag ? data.AsSpan(0, 2) : PacketPayload(data);

    // The caller must be revisited even though both paths use the same root.
    static int LaterRange([Owned] int[] data, bool flag)
    {
        var view = ChooseSlice(data, flag);
        data[2] = 1;
        return view[0];
    }

    static int OutsideBoth([Owned] int[] data, bool flag)
    {
        var view = ChooseSlice(data, flag);
        data[4] = 1;
        return view[0];
    }

    [return: BorrowedFrom(nameof(a), nameof(b))]
    static ReadOnlySpan<int> EitherPacket([Borrowed] int[] a, [Borrowed] int[] b, bool flag)
        => flag ? ReadHeader(a) : ReadHeader(b);

    static int EitherPacketMoved([Owned] int[] a, [Owned] int[] b, bool flag)
    {
        var view = EitherPacket(a, b, flag);
        SendPacket(b);
        return view[0];
    }

    [return: BorrowedFrom(nameof(a))]
    static ReadOnlySpan<int> WrongPacket([Borrowed] int[] a, [Borrowed] int[] b)
        => new ReadOnlySpan<int>(b, 0, 1);

    [return: BorrowedMutFrom(nameof(a))]
    static Span<int> WrongPacketBranch([BorrowedMut] int[] a, [BorrowedMut] int[] b, bool flag)
        => flag ? a.AsSpan(0, 1) : b.AsSpan(0, 1);

    [return: BorrowedMutFrom(nameof(data))]
    static Span<int> FreshPacket([BorrowedMut] int[] data) => new int[2].AsSpan(0, 2);

    static Span<int> UndeclaredSpan([BorrowedMut] int[] data) => data.AsSpan(0, 1);

    [return: BorrowedMutFrom(nameof(data))]
    static Span<int> DynamicSlice([BorrowedMut] int[] data, int start)
        => data.AsSpan(start, 2);

    static int DynamicConflict([Owned] int[] data, int start)
    {
        var view = DynamicSlice(data, start);
        data[3] = 1;
        return view[0];
    }

    [NoEscape, CheckOwnership]
    static int PacketInScope(Arena arena)
    {
        using (arena.OpenObjectScope())
        {
            var view = Header(new int[2]);
            view[0] = 1;
            return view[0];
        }
    }

    [NoEscape, CheckOwnership]
    static int PacketOutOfScope(Arena arena)
    {
        Span<int> saved;
        using (arena.OpenObjectScope())
            saved = Header(new int[2]);
        return saved[0];
    }
}
