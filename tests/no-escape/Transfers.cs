using System;
using System.Data.Common;

// Expected failures in this fixture are checked alongside the positive
// results. No database or arena runs here.
public static class Transfers
{
    static int Consume([Owned] byte[] data) => data.Length;

    [return: BorrowedFrom(nameof(data))]
    static byte[] View([Borrowed] byte[] data) => data;

    [return: BorrowedFrom(nameof(a), nameof(b))]
    static byte[] Choose([Borrowed] byte[] a, [Borrowed] byte[] b, bool left)
        => left ? a : b;

    [CheckOwnership]
    static int Fresh() => Consume(new byte[8]);

    [CheckOwnership]
    static int Unknown(byte[] data) => Consume(data);

    [CheckOwnership]
    static int LocalMove()
    {
        var data = new byte[8];
        var view = View(data);
        Consume(data);
        return view.Length;
    }

    static int LastUse([Owned] byte[] data)
    {
        int n = View(data).Length;
        return n + Consume(data);
    }

    static int Reassign([Owned] byte[] data)
    {
        Consume(data);
        data = new byte[4];
        return Consume(data);
    }

    static int ReuseOwner([Owned] byte[] data)
    {
        Consume(data);
        return data.Length;
    }

    static int ReuseAlias([Owned] byte[] data)
    {
        var alias = data;
        Consume(data);
        return alias.Length;
    }

    static int ReuseView([Owned] byte[] data)
    {
        var view = View(data);
        Consume(data);
        return view.Length;
    }

    static int BranchMove([Owned] byte[] data, bool send)
    {
        if (send) Consume(data);
        return data.Length;
    }

    static int MoveOnce([Owned] byte[] data, bool send)
        => send ? Consume(data) : View(data).Length;

    static int RepeatedMove([Owned] byte[] data, int count)
    {
        while (count > 0) { Consume(data); count--; }
        return 0;
    }

    static int DistinctOwners([Owned] byte[] a, [Owned] byte[] b)
    {
        var view = View(a);
        Consume(b);
        return view.Length;
    }

    static int EitherLifetime([Owned] byte[] a, [Owned] byte[] b, bool left)
    {
        var view = Choose(a, b, left);
        Consume(b);
        return view.Length;
    }

    static int TwoTransfers([Owned] byte[] a, [Owned] byte[] b)
        => Consume(a) + Consume(b);

    static int SameTransfer([Owned] byte[] data) => TwoTransfers(data, data);

    static int TakeBorrow([Owned] byte[] data) => Consume(View(data));

    static void ReadOnlyWrite([Borrowed] byte[] data) => data[0] = 7;

    static int UnmarkedAlias([Borrowed] byte[] data, byte[] possibleAlias)
    {
        possibleAlias[0] = 1;
        return data[0];
    }

    [return: BorrowedFrom(nameof(b))]
    static byte[] Forward([Borrowed] byte[] a, [Borrowed] byte[] b) => View(b);

    static int ForwardedMove([Owned] byte[] a, [Owned] byte[] b)
    {
        var view = Forward(a, b);
        Consume(b);
        return view.Length;
    }

    static int ReadBeforeWrite([Owned] byte[] data)
    {
        int n = View(data)[0];
        data[0] = 7;
        return n;
    }

    static int ReadAfterWrite([Owned] byte[] data)
    {
        var view = View(data);
        data[0] = 7;
        return view[0];
    }

    sealed class Buffer { public int Count; }

    static int TakeBuffer([Owned] Buffer buffer) => buffer.Count;

    static int ReadMovedField([Owned] Buffer buffer)
    {
        TakeBuffer(buffer);
        return buffer.Count;
    }

    static void MutateBorrow([Borrowed] Buffer buffer) => buffer.Count = 7;

    static int Pending([Borrowed] Buffer view, int _) => view.Count;
    static int ReadPending([Owned] Buffer buffer)
        => Pending(buffer, TakeBuffer(buffer));

    static byte[] saved;
    static void SaveBorrow([Borrowed] byte[] data) => saved = data;

    [return: BorrowedFrom(nameof(a))]
    static byte[] WrongSource([Borrowed] byte[] a, [Borrowed] byte[] b) => b;

    [return: BorrowedFrom(nameof(a))]
    static byte[] PartlyFresh([Borrowed] byte[] a, bool copy) => copy ? new byte[8] : a;

    [return: BorrowedFrom("missing")]
    static byte[] BadName([Borrowed] byte[] a) => a;

    static int Conflict([Owned, Borrowed] byte[] data) => data.Length;

    static int Scalar([Owned] int value) => value;

    static byte[] MissingDeclaration([Borrowed] byte[] a) => a;

    [return: BorrowedFrom(nameof(text))]
    public static string RowView([Borrowed] string text) => text;

    [NoEscape, CheckOwnership]
    static int LocalRow(Arena arena)
    {
        using (arena.OpenObjectScope())
            return Consume(new byte[8]);
    }

    [NoEscape, CheckOwnership]
    static int ExpiredRow(Arena arena)
    {
        byte[] view;
        using (arena.OpenObjectScope())
            view = View(new byte[8]);
        return view.Length;
    }

    [NoEscape]
    static int Live(Arena arena, DbDataReader reader)
    {
        using (arena.OpenObjectScope())
            return RowView(reader.GetString(0)).Length;
    }

    [NoEscape]
    static string Escapes(Arena arena, DbDataReader reader)
    {
        using (arena.OpenObjectScope())
            return RowView(reader.GetString(0));
    }

    [NoEscape]
    static string Copied(Arena arena, DbDataReader reader)
    {
        using (var scope = arena.OpenObjectScope())
            return scope.CopyOut(RowView(reader.GetString(0)));
    }

    public static void Edit([BorrowedMut] byte[] data) => data[0] = 1;

    static int Reborrow([BorrowedMut] byte[] data)
    {
        Edit(data);
        return data[0];
    }

    static int AfterLoan([Owned] byte[] data)
    {
        Edit(data);
        return Consume(data);
    }

    static void EditShared([Borrowed] byte[] data) => Edit(data);

    static int MoveLoan([BorrowedMut] byte[] data) => Consume(data);

    static int MaybeLoan([BorrowedMut] byte[] data, bool fresh)
        => Consume(fresh ? new byte[4] : data);

    static void EditAndRead([BorrowedMut] byte[] dest, [Borrowed] byte[] src)
        => dest[0] = src[0];

    static void EditAlias([Owned] byte[] data) => EditAndRead(data, data);

    static void TwoLoans([BorrowedMut] byte[] a, [BorrowedMut] byte[] b)
        => EditAndRead(a, b);

    static void SameLoan([Owned] byte[] data) => TwoLoans(data, data);

    static int StaleAfterLoan([Owned] byte[] data)
    {
        var view = View(data);
        Edit(data);
        return view.Length;
    }

    [return: BorrowedFrom(nameof(data))]
    static byte[] EditThenView([BorrowedMut] byte[] data)
    {
        Edit(data);
        return data;
    }

    static void WriteReturnedLoan([Owned] byte[] data) => EditThenView(data)[0] = 2;

    static void SaveLoan([BorrowedMut] byte[] data) => saved = data;

    [return: Owned]
    static byte[] Create() => new byte[4];

    [return: Owned]
    public static byte[] HandBack([Owned] byte[] data) => data;

    [return: Owned]
    static byte[] ReplaceOrKeep([Owned] byte[] data, bool reset)
        => reset ? Create() : HandBack(data);

    [CheckOwnership]
    static int Chain()
    {
        var data = HandBack(Create());
        Edit(data);
        return Consume(data);
    }

    [CheckOwnership]
    static int IndependentFactories()
    {
        var a = Create();
        var b = Create();
        return TwoTransfers(a, b);
    }

    static int ReuseAfterHandBack([Owned] byte[] data)
    {
        var view = View(data);
        var current = HandBack(data);
        return current.Length + view.Length;
    }

    static int ReassignedOwner([Owned] byte[] data)
    {
        data = HandBack(data);
        return Consume(data);
    }

    [return: Owned]
    static byte[] StealShared([Borrowed] byte[] data) => data;

    [return: Owned]
    static byte[] StealLoan([BorrowedMut] byte[] data) => data;

    [return: Owned]
    static byte[] SometimesStolen([BorrowedMut] byte[] data, bool reset)
        => reset ? Create() : data;

    [return: Owned]
    static byte[] ReturnMoved([Owned] byte[] data)
    {
        Consume(data);
        return data;
    }

    [return: Owned, BorrowedFrom(nameof(data))]
    static byte[] Contradiction([Borrowed] byte[] data) => data;

    sealed class Packet
    {
        public byte[] Data;
        public Packet(byte[] data) => Data = data;
    }

    sealed class Message
    {
        public Packet Body { get; }
        public Message(Packet body) => Body = body;
    }

    [return: BorrowedFrom(nameof(packet))]
    static byte[] Payload([Borrowed] Packet packet) => packet.Data;

    [return: BorrowedFrom(nameof(message))]
    static byte[] Nested([Borrowed] Message message) => Payload(message.Body);

    [return: BorrowedFrom(nameof(a))]
    static byte[] WrongChild([Borrowed] Packet a, [Borrowed] Packet b) => b.Data;

    static int Send([Owned] Packet packet) => packet.Data.Length;

    static int ReadThenSend([Owned] Packet packet)
    {
        int size = Payload(packet).Length;
        return size + Send(packet);
    }

    static int StaleChild([Owned] Packet packet)
    {
        var view = Payload(packet);
        Send(packet);
        return view.Length;
    }

    static void WriteChild([Owned] Packet packet) => packet.Data[0] = 1;

    static int MoveChild([Owned] Packet packet) => Consume(packet.Data);

    [return: Owned]
    static byte[] StealChild([Owned] Packet packet) => packet.Data;

    [NoEscape, CheckOwnership]
    static int LocalOwner(Arena arena)
    {
        using (arena.OpenObjectScope())
            return Consume(HandBack(Create()));
    }

    [NoEscape, CheckOwnership]
    static int ExpiredOwner(Arena arena)
    {
        byte[] data;
        using (arena.OpenObjectScope())
            data = HandBack(Create());
        return data.Length;
    }

    [NoEscape]
    static int OuterOwner(Arena arena, [Owned] byte[] data)
    {
        using (arena.OpenObjectScope())
            data = HandBack(data);
        return Consume(data);
    }

    // An unmarked result grants no ownership. A write can only end the
    // views of a source it can name, so no view of this array is checked.
    public static byte[] Unmarked() => new byte[4];

    [CheckOwnership]
    static int ReadUnmarked()
    {
        var data = Unmarked();
        return data[0] + data.Length;
    }

    [CheckOwnership]
    static int ViewUnmarked()
    {
        var data = Unmarked();
        var view = View(data);
        data[0] = 7;
        return view[0];
    }

    [CheckOwnership]
    static int ViewEitherSource([Owned] byte[] data, bool left)
    {
        var other = Unmarked();
        var view = Choose(data, other, left);
        other[0] = 7;
        return view[0];
    }

    // The helper has no contract, so its own array has no owner either.
    static int ViewOwnArray(byte[] source)
    {
        var copy = new byte[4];
        var view = View(copy);
        copy[0] = source[0];
        return view[0];
    }

    [CheckOwnership]
    static int ViewInHelper([Borrowed] byte[] source) => ViewOwnArray(source);
}
