using System;
using System.Buffers;

static class ReferenceSlots
{
    sealed class Box { public int Value; }

    static void Take([Owned] byte[] data) { }
    static void Edit([BorrowedMut] ref byte[] data) => data[0] = 1;
    static void Forward([BorrowedMut] ref byte[] data) => Edit(ref data);
    static int Read([Borrowed] in byte[] data) => data.Length;

    [return: BorrowedFrom(nameof(data))]
    static byte[] View([Borrowed] byte[] data) => data;

    static void Grow([BorrowedMut] ref byte[] buffer)
    {
        var bigger = ArrayPool<byte>.Shared.Rent(buffer.Length * 2);
        Array.Copy(buffer, bigger, buffer.Length);
        ArrayPool<byte>.Shared.Return(buffer);
        buffer = bigger;
    }

    [CheckOwnership]
    static int GrowLocal()
    {
        var buffer = ArrayPool<byte>.Shared.Rent(8);
        Grow(ref buffer);
        Forward(ref buffer);
        var size = Read(in buffer);
        ArrayPool<byte>.Shared.Return(buffer);
        return size;
    }

    static int StillLive([Owned] byte[] data)
    {
        var view = View(data);
        Read(in data);
        return view.Length;
    }

    static void ResetObject([BorrowedMut] ref object value) => value = new object();
    static void Reset([BorrowedMut] ref Box box)
    {
        box.Value = 1;
        box = new Box();
    }

    static int ResetBox([Owned] Box box)
    {
        Reset(ref box);
        return box.Value;
    }

    [return: Owned]
    static byte[] Exchange([BorrowedMut] ref byte[] data)
    {
        var old = data;
        data = new byte[1];
        return old;
    }

    static int ReadAfterEdit([Owned] byte[] data)
    {
        var view = View(data);
        Edit(ref data);
        return view.Length;
    }

    static int ReadAfterGrow([Owned] byte[] data)
    {
        var view = View(data);
        Grow(ref data);
        return view.Length;
    }

    static int OldAlias([Owned] Box box)
    {
        var old = box;
        Reset(ref box);
        return old.Value;
    }

    static void MissingReplacement([BorrowedMut] ref byte[] data, bool refill)
    {
        Take(data);
        if (refill) data = new byte[1];
    }

    static void Empty([BorrowedMut] ref byte[] data) => data = null;
    static void SharedWrite([Borrowed] in Box box) => box.Value = 2;
    static void SharedRefill([BorrowedMut] ref Box box, [Borrowed] Box other) => box = other;
    static void TwoOwners([BorrowedMut] ref Box box, [BorrowedMut] ref Box other) => box = other;
    static void SameVariable([Owned] Box box) => TwoOwners(ref box, ref box);
    static void NoOwner([BorrowedMut] byte[] data) => Edit(ref data);

    [return: Owned]
    static byte[] Duplicate([BorrowedMut] ref byte[] data) => data;

    static int Interrupted([Owned] byte[] data)
    {
        try { Grow(ref data); }
        catch { return data.Length; }
        return 0;
    }

    static void Swap([BorrowedMut] ref Box a, [BorrowedMut] ref Box b)
    {
        var saved = a;
        a = b;
        b = saved;
    }
    static void SwapSame([Owned] Box a) => Swap(ref a, ref a);
    static void SwapSeparate([Owned] Box a, [Owned] Box b) => Swap(ref a, ref b);
    static void Edit([BorrowedMut] ref byte[] data, [Borrowed] byte[] other) => data[0] = other[0];
    static void EditAlias([Owned] byte[] data) => Edit(ref data, data);
    static void EditSeparate([Owned] byte[] data, [Borrowed] byte[] other) => Edit(ref data, other);

    static void InterruptedGrow([BorrowedMut] ref byte[] data, bool fail)
    {
        var bigger = ArrayPool<byte>.Shared.Rent(data.Length * 2);
        ArrayPool<byte>.Shared.Return(data);
        if (fail) throw new InvalidOperationException();
        data = bigger;
    }

    static int ReadInCatch([Owned] byte[] data, bool fail)
    {
        try { InterruptedGrow(ref data, fail); }
        catch (InvalidOperationException) { return data.Length; }
        return data.Length;
    }

    static void CopyToShared([Owned] byte[] source, [Borrowed] byte[] target) =>
        Array.Copy(source, 0, target, 0, 1);
    static void CopyObjects([Owned] Box[] source, [Owned] Box[] target) => Array.Copy(source, target, 1);

    static void ReplaceWithBoxes([BorrowedMut] ref object slot) => slot = new Box[1];

    [CheckOwnership]
    static void CopyAfterObjectReplacement()
    {
        object source = new byte[1], target = new byte[1];
        ReplaceWithBoxes(ref source);
        ReplaceWithBoxes(ref target);
        Array.Copy((Array)source, (Array)target, 1);
    }

    static void CopyAfterTypedEdit([Owned] byte[] data)
    {
        Edit(ref data);
        Array.Copy(data, new byte[1], 1);
    }

    [return: Owned]
    static byte[] MakeBytes() => new byte[1];

    [CheckOwnership]
    static void CopyOwner() => Array.Copy(MakeBytes(), new byte[1], 1);

    static void CopyView([Borrowed] byte[] data) => Array.Copy(View(data), 0, MakeBytes(), 0, 1);
    static void CopyIntoView([Borrowed] byte[] data) => Array.Copy(MakeBytes(), View(data), 1);

    // Unsupported forms must stay skipped.
    static void OwnedRef([Owned] ref byte[] data) { }
    static void WrongModifier([Borrowed] ref Box box) { }
    static ref Box RefResult([BorrowedMut] ref Box box) => ref box;
    static void RefLocal([Owned] Box a, [Owned] Box b, bool first)
    {
        ref Box slot = ref (first ? ref a : ref b);
        Reset(ref slot);
        slot.Value = 3;
    }
    sealed class Holder { public Box Child = new Box(); }
    static void FieldAddress([Owned] Holder h) => Reset(ref h.Child);
}
