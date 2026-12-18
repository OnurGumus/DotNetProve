// Each bad use is intentional. The snapshots distinguish a rejected access
// from a skipped check and exercise both widths.
public static class Graphs
{
    public sealed class Box
    {
        [Owned] public byte[] Data;
    }

    public sealed class Pair
    {
        [Owned] public byte[] Left;
        [Owned] public byte[] Right;
        public Pair(byte[] data)
        {
            Left = data;
            Right = data;
        }
    }

    sealed class Node
    {
        [Owned] public Node Next;
        [Owned] public Box Box;
    }

    static void SetBox([BorrowedMut] Node node, [Owned] Box box) => node.Box = box;

    static void CrossRootCycle([Owned] Node first, [Owned] Node second)
    {
        first.Next = second;
        second.Next = first;
    }

    static int Take([Owned] byte[] data) => data.Length;
    static int TakeBox([Owned] Box box) => box.Data.Length;

    [return: Owned]
    static Box Pack([Owned] byte[] data)
    {
        var box = new Box();
        box.Data = data;
        return box;
    }

    static void Replace([BorrowedMut] Box box, [Owned] byte[] data)
        => box.Data = data;

    static int AfterStore([Owned] Box box, [Owned] byte[] data)
    {
        var alias = data;
        box.Data = data;
        return alias.Length;
    }

    static void StoreTwice([Owned] Box a, [Owned] Box b, [Owned] byte[] data)
    {
        a.Data = data;
        b.Data = data;
    }

    static void SharedTarget([Borrowed] Box box, [Owned] byte[] data)
        => box.Data = data;

    static void StoreLoan([Owned] Box box, [BorrowedMut] byte[] data)
        => box.Data = data;

    static void Cycle([Owned] Node node) => node.Next = node;

    [return: BorrowedMutFrom(nameof(data))]
    public static byte[] Lend([BorrowedMut] byte[] data) => data;

    [return: BorrowedMutFrom(nameof(box))]
    public static byte[] EditData([BorrowedMut] Box box) => box.Data;

    [return: BorrowedFrom(nameof(box))]
    static byte[] ReadData([Borrowed] Box box) => box.Data;

    [return: BorrowedMutFrom(nameof(node))]
    static byte[] NestedLoan([BorrowedMut] Node node) => EditData(node.Box);

    [return: BorrowedMutFrom(nameof(a))]
    static byte[] OtherRoot([BorrowedMut] Box a, [BorrowedMut] Box b) => b.Data;

    [return: BorrowedMutFrom(nameof(data))]
    static byte[] Upgrade([Borrowed] byte[] data) => data;

    [return: BorrowedMutFrom(nameof(box))]
    static byte[] UpgradeChild([BorrowedMut] Box box) => ReadData(box);

    [return: BorrowedMutFrom(nameof(data))]
    static byte[] Unrelated([BorrowedMut] byte[] data) => new byte[4];

    [CheckOwnership]
    static int LastLoanUse()
    {
        var box = Pack(new byte[4]);
        var view = EditData(box);
        view[0] = 3;
        view[1] = view[0];
        return TakeBox(box);
    }

    static int AfterRootRead([Owned] byte[] data)
    {
        var edit = Lend(data);
        int n = data.Length;
        edit[0] = 1;
        return n;
    }

    static int AfterRootMove([Owned] byte[] data)
    {
        var edit = Lend(data);
        Take(data);
        return edit.Length;
    }

    static int AfterSecondLoan([Owned] byte[] data)
    {
        var old = Lend(data);
        var current = Lend(data);
        current[0] = 1;
        return old[0];
    }

    static int ReborrowFromLoan([Owned] byte[] data)
    {
        var loan = Lend(data);
        var inner = Lend(loan);
        inner[0] = 1;
        return data.Length;
    }

    static int MoveReturnedLoan([Owned] byte[] data) => Take(Lend(data));

    [return: Owned]
    static byte[] ClaimChild([Owned] Box box) => box.Data;

    static void ReborrowAndWrite([Owned] Box box)
    {
        var view = EditData(box);
        Transfers.Edit(view);
        view[1] = 2;
    }

    static int AfterReplacement([Owned] Box box)
    {
        var old = ReadData(box);
        Replace(box, new byte[8]);
        return old.Length;
    }

    static int AfterDirectReplacement([Owned] Box box)
    {
        var old = EditData(box);
        box.Data = new byte[8];
        return old.Length;
    }

    static int ConditionalReplace([Owned] Box box, bool change)
    {
        var old = ReadData(box);
        if (change) box.Data = new byte[8];
        return old.Length;
    }

    [return: BorrowedMutFrom(nameof(a), nameof(b))]
    static byte[] Either([BorrowedMut] Box a, [BorrowedMut] Box b, bool left)
        => left ? a.Data : b.Data;

    static int EitherStale([Owned] Box a, [Owned] Box b, bool left)
    {
        var edit = Either(a, b, left);
        TakeBox(b);
        return edit.Length;
    }

    static int SeparateRoots([Owned] Box a, [Owned] Box b)
    {
        var edit = EditData(a);
        TakeBox(b);
        edit[0] = 1;
        return edit.Length;
    }

    [CheckOwnership]
    static int SharedSiblings()
    {
        var pair = new Pair(new byte[8]);
        var left = pair.Left;
        pair.Right[0] = 1;
        return left[0];
    }

    [CheckOwnership]
    static int SequentialSiblings()
    {
        var pair = new Pair(new byte[8]);
        pair.Left[0] = 1;
        return pair.Right[0];
    }

    [CheckOwnership]
    static int ConstructorMove()
    {
        var source = new byte[8];
        var pair = new Pair(source);
        return pair.Left.Length + source.Length;
    }

    [NoEscape]
    static void StoreRow(Arena arena, [Owned] Box box)
    {
        using (arena.OpenObjectScope())
            box.Data = new byte[8];
    }

    [NoEscape, CheckOwnership]
    static int ExpiredLoan(Arena arena)
    {
        byte[] edit;
        using (arena.OpenObjectScope())
            edit = Lend(new byte[8]);
        return edit.Length;
    }
}
