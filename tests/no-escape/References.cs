using System.Collections.Generic;
using System.Runtime.InteropServices;

// A reference to a number is checked like a span of one element. ref and out
// need exclusive access to the storage. in and ref readonly only read it.
public static class References
{
    sealed class Totals
    {
        public int A, B;
        public int Sum() => A + B;
    }

    sealed class Holder
    {
        [Owned] public Totals Inner;
        public Holder(Totals inner) => Inner = inner;
    }

    [StructLayout(LayoutKind.Explicit)]
    sealed class Overlay
    {
        [FieldOffset(0)] public int A;
        [FieldOffset(0)] public int B;
    }

    static void Add(ref int total, int n) => total = total + n;
    static int Read(in int n) => n;
    static int ReadBoth(in int a, in int b) => a + b;
    static int ReadExplicit(ref readonly int n) => n;
    static bool TryRead([Borrowed] Totals t, out int n) { n = t.A; return n != 0; }
    static void Swap(ref int a, ref int b) { int old = a; a = b; b = old; }
    static int AddRead(ref int total, in int n) { total = total + n; return n; }
    static void AddScoped(scoped ref int total) => total = total + 1;
    static void Collect(Totals t, ref int total) => total = total + t.A;
    static void Bump(Totals t) => Add(ref t.A, 1);
    static void Forward(ref int total) { Add(ref total, 1); AddScoped(ref total); }
    static int Sum([Borrowed] Totals t) => t.Sum();
    static void Edit([BorrowedMut] Totals t) => t.A = 7;
    static void Take([Owned] Totals t) => t.A = 7;

    [return: BorrowedFrom(nameof(t))]
    static Totals View([Borrowed] Totals t) => t;

    // Proves.
    static int Local([Borrowed] Totals t)
    {
        int n = t.A;
        Add(ref n, 1);
        n = n + 1;
        Forward(ref n);
        return n;
    }

    static int Argument([Borrowed] Totals t, int n) { Add(ref n, t.A); return n; }
    static int OutLocal([Borrowed] Totals t) => TryRead(t, out int n) ? n : 0;
    static int ReadShared([Borrowed] Totals t) => ReadBoth(in t.A, in t.A) + ReadExplicit(in t.B);
    static int ReadElement([Borrowed] int[] data) => ReadBoth(in data[0], in data[0]);
    static void EditField([BorrowedMut] Totals t) { Add(ref t.A, 1); Add(ref t.A, 2); }
    static void SwapFields([BorrowedMut] Totals t) => Swap(ref t.A, ref t.B);
    static void SwapElements([BorrowedMut] int[] data) => Swap(ref data[0], ref data[1]);
    static void Inferred([BorrowedMut] Totals t) => Bump(t);
    static int CollectLocal([Borrowed] Totals t) { int n = 0; Collect(t, ref n); return n; }
    static void Parameter([Borrowed] Totals t, ref int total) => Add(ref total, t.A);
    static void Marked([BorrowedMut] ref int total, [Borrowed] in int n) => Add(ref total, n);
    static int FreshField([Borrowed] Totals s) { var t = new Totals(); Add(ref t.A, 1); return Sum(t); }

    static int RefLocal([BorrowedMut] Totals t)
    {
        ref int a = ref t.A;
        a = 1;
        Add(ref a, 1);
        t.B = 2;
        a = 3;
        return t.A;
    }

    static int LoopLocal([Borrowed] int[] data)
    {
        int total = 0;
        for (int k = 0; k < data.Length; k++) Add(ref total, data[k]);
        return total;
    }

    // Fails: a write through a shared borrow.
    static void EditBorrowed([Borrowed] Totals t) => Add(ref t.A, 1);
    static void OutBorrowed([Borrowed] Totals t, [Borrowed] Totals u) => TryRead(t, out u.A);
    static void EditBorrowedElement([Borrowed] int[] data) => Add(ref data[0], 1);
    static void EditView([Owned] Totals t) => Add(ref View(t).A, 1);
    static void InferredBorrowed([Borrowed] Totals t) => Bump(t);
    static void RefLocalBorrowed([Borrowed] Totals t) { ref int a = ref t.A; a = 1; }

    static void EditEither([Owned] int[] own, [Borrowed] Totals t, bool first)
    {
        int n = 0;
        ref int a = ref n;
        if (first) a = ref t.A;
        a = 1;
    }

    // Fails: two arguments name the same storage, and one may write it.
    static int SameLocal([Borrowed] Totals t) { int n = t.A; Swap(ref n, ref n); return n; }
    static void SameField([BorrowedMut] Totals t) => Swap(ref t.A, ref t.A);
    static int ReadAndWrite([BorrowedMut] Totals t) => AddRead(ref t.A, in t.A);
    static void FieldOfArgument([BorrowedMut] Totals t) => Collect(t, ref t.A);
    static bool OutOfArgument([BorrowedMut] Totals t) => TryRead(t, out t.B);
    static void SameElement([BorrowedMut] int[] data) => Swap(ref data[1], ref data[1]);
    static void AnyElement([BorrowedMut] int[] data, int k) => Swap(ref data[0], ref data[k]);

    // Fails: a reference is used after another write to its storage.
    static int StaleAfterStore([BorrowedMut] Totals t) { ref readonly int a = ref t.A; t.A = 2; return a; }
    static int StaleAfterCall([BorrowedMut] Totals t) { ref readonly int a = ref t.A; Add(ref t.A, 1); return a; }
    static int StaleAfterEdit([BorrowedMut] Totals t) { ref readonly int a = ref t.A; Edit(t); return a; }
    static int StaleAfterMove([Owned] Totals t) { ref readonly int a = ref t.A; Take(t); return a; }
    static int StaleView([BorrowedMut] Totals t) { var view = View(t); Add(ref t.A, 1); return view.B; }

    static int StaleLocal([Borrowed] Totals t)
    {
        int n = t.A;
        ref readonly int a = ref n;
        n = 5;
        return a;
    }

    static int StaleSecond([BorrowedMut] Totals t)
    {
        ref int a = ref t.A;
        ref int b = ref t.A;
        a = 1;
        return b;
    }

    // The same object is read through a view and written through its owner.
    static int StaleChild([Owned] Holder h)
    {
        var view = ViewHolder(h);
        ref readonly int a = ref view.Inner.A;
        h.Inner.A = 2;
        return a;
    }

    [return: BorrowedFrom(nameof(h))]
    static Holder ViewHolder([Borrowed] Holder h) => h;

    sealed class Buffer
    {
        [Owned] public int[] Data;
        public Buffer(int[] data) => Data = data;
    }

    [return: BorrowedFrom(nameof(b))]
    static Buffer ViewBuffer([Borrowed] Buffer b) => b;

    static void Fill([Owned] int[] data) => data[0] = 9;

    // Proves: a copy is the same reference, and each address is still valid.
    static int CopiedReference([BorrowedMut] Totals t)
    {
        ref int a = ref t.A;
        ref int b = ref a;
        b = 1;
        a = 2;
        return b;
    }

    static int MixedReference([BorrowedMut] Totals t, bool first)
    {
        ref int a = ref t.A;
        if (first) a = ref t.B;
        a = 1;
        Add(ref a, 1);
        return a;
    }

    static int ReadChildElement([Owned] Buffer b)
    {
        ref readonly int a = ref ViewBuffer(b).Data[0];
        return a;
    }

    // Many addresses of the same few elements need only a few slots.
    static void ManyElements([BorrowedMut] int[] data)
    {
        data[0] += data[1]; data[1] += data[2]; data[2] += data[3]; data[3] += data[0];
        data[1] += data[2]; data[2] += data[3]; data[3] += data[0]; data[0] += data[1];
        data[2] += data[3]; data[3] += data[0]; data[0] += data[1]; data[1] += data[2];
        data[3] += data[0]; data[0] += data[1]; data[1] += data[2]; data[2] += data[3];
        data[0] += data[1]; data[1] += data[2]; data[2] += data[3]; data[3] += data[0];
        data[1] += data[2]; data[2] += data[3]; data[3] += data[0]; data[0] += data[1];
        data[2] += data[3]; data[3] += data[0]; data[0] += data[1]; data[1] += data[2];
        data[3] += data[0]; data[0] += data[1]; data[1] += data[2]; data[2] += data[3];
        data[0] += data[1]; data[1] += data[2]; data[2] += data[3]; data[3] += data[0];
        data[1] += data[2]; data[2] += data[3]; data[3] += data[0]; data[0] += data[1];
        data[2] += data[3]; data[3] += data[0]; data[0] += data[1]; data[1] += data[2];
        data[3] += data[0]; data[0] += data[1]; data[1] += data[2]; data[2] += data[3];
        data[0] += data[1]; data[1] += data[2]; data[2] += data[3]; data[3] += data[0];
        data[1] += data[2]; data[2] += data[3]; data[3] += data[0]; data[0] += data[1];
        data[2] += data[3]; data[3] += data[0]; data[0] += data[1]; data[1] += data[2];
    }

    // Fails: the array was reached through a view of its owner, and then
    // written, replaced or taken out through the owner.
    static int StaleChildElement([Owned] Buffer b)
    {
        ref readonly int a = ref ViewBuffer(b).Data[0];
        b.Data[0] = 2;
        return a;
    }

    static int StaleReplacedArray([Owned] Buffer b, [Owned] int[] other)
    {
        ref readonly int a = ref ViewBuffer(b).Data[0];
        b.Data = other;
        return a;
    }

    static int StaleTakenArray([Owned] Buffer b)
    {
        ref readonly int a = ref ViewBuffer(b).Data[0];
        Fill(System.Threading.Interlocked.Exchange(ref b.Data, null!));
        return a;
    }

    // Fails: an out argument assigns the variable, also when nothing is found.
    static int StaleLookup([Borrowed, DefaultComparer] Dictionary<int, int> items, int key)
    {
        int n = 1;
        ref readonly int a = ref n;
        items.TryGetValue(key, out n);
        return a;
    }

    static int StaleRemove([BorrowedMut, DefaultComparer] Dictionary<int, int> items, int key)
    {
        int n = 1;
        ref readonly int a = ref n;
        if (items.Remove(key, out n)) return 0;
        return a;
    }

    static int StaleDequeue([BorrowedMut] Queue<int> items)
    {
        int n = 1;
        ref readonly int a = ref n;
        items.TryDequeue(out n);
        return a;
    }

    static int StalePop([BorrowedMut] Stack<int> items)
    {
        int n = 1;
        ref readonly int a = ref n;
        if (items.TryPop(out n)) return 0;
        return a;
    }

    // Fails: b may be the same reference as a, or a second one to t.A.
    static int StaleEither([BorrowedMut] Totals t, bool again)
    {
        ref int a = ref t.A;
        ref int b = ref a;
        if (again) b = ref t.A;
        b = 5;
        return a;
    }

    // Fails: a keeps the reference from an earlier iteration.
    static int StaleFromLoop([BorrowedMut] Totals t, int count)
    {
        int n = 0;
        ref int a = ref n;
        while (count > 0)
        {
            ref int b = ref t.A;
            b = count;
            count = count - a;
            a = ref b;
        }
        return a;
    }

    // Skipped: fields may overlap, or the modifier contradicts the attribute.
    static void Overlapping([BorrowedMut] Overlay o) => Swap(ref o.A, ref o.B);
    static int SharedRef([Borrowed] ref int n) => n;
    static int LoanedIn([BorrowedMut] in int n) => n;

    static void ChildArray([Owned] Buffer b) => Add(ref b.Data[0], 1);
    static void ChildField([Owned] Holder h) => Add(ref h.Inner.A, 1);
    static void SharedChildField([Borrowed] Holder h) => Add(ref h.Inner.A, 1);

    static int StaleSpanRef([BorrowedMut] System.Span<int> words)
    {
        ref int a = ref words[0];
        ref int b = ref words[0];
        Add(ref b, 1);
        return a;
    }

    static int StaleSpanWrite([BorrowedMut] System.Span<int> words)
    {
        ref int a = ref words[0];
        words[0] = 1;
        return a;
    }

    static int SeparateSpanRefs([BorrowedMut] System.Span<int> words)
    {
        ref int a = ref words[0];
        ref int b = ref words[1];
        Add(ref b, 1);
        return a + words[1];
    }

    static int CopiedSpanRef([BorrowedMut] System.Span<int> words)
    {
        ref int a = ref words[0];
        ref int b = ref a;
        Add(ref b, 1);
        return a;
    }
}
