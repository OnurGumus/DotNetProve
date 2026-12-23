using System;
using System.Buffers;
using System.Data.Common;
using System.IO;
public static class HandlerLoans
{
    static int TakeBytes([Owned] byte[] d) => d.Length;

    [return: Owned]
    static byte[] MakeBytes() => new byte[4];

    [CheckOwnership]
    static int PoolFinally()
    {
        var b = ArrayPool<byte>.Shared.Rent(16);
        try
        {
            b[0] = 1;
            return b[0];
        }
        finally
        {
            ArrayPool<byte>.Shared.Return(b);
        }
    }

    // The check does not find leaks. The result has to say so.
    [CheckOwnership]
    static void PoolNeverReturned()
    {
        var b = ArrayPool<byte>.Shared.Rent(16);
        b[0] = 1;
    }

    [CheckOwnership]
    static int PoolMaybeNull(bool big)
    {
        byte[] b = null;
        try
        {
            if (big)
            {
                b = ArrayPool<byte>.Shared.Rent(16);
                return b[0];
            }
            return 1;
        }
        finally
        {
            if (b != null) ArrayPool<byte>.Shared.Return(b);
        }
    }

    [CheckOwnership]
    static int PoolReturnedEarly()
    {
        byte[] b = ArrayPool<byte>.Shared.Rent(16);
        try
        {
            int n = b[0];
            ArrayPool<byte>.Shared.Return(b);
            b = null;
            return n;
        }
        finally
        {
            if (b != null) ArrayPool<byte>.Shared.Return(b);
        }
    }

    [CheckOwnership]
    static long UsingStream(string path)
    {
        using var s = File.OpenRead(path);
        return s.Length;
    }

    [CheckOwnership]
    static int UsingThenMove(string path, [Owned] byte[] d)
    {
        using (var s = File.OpenRead(path))
        {
            d[0] = (byte)s.ReadByte();
        }
        return TakeBytes(d);
    }

    [return: Owned]
    static byte[] OwnerFromTry()
    {
        try
        {
            return MakeBytes();
        }
        finally
        {
            Console.WriteLine("x");
        }
    }

    [CheckOwnership]
    static int CatchThenMove([Owned] byte[] d)
    {
        try
        {
            d[0] = 1;
        }
        catch (IndexOutOfRangeException)
        {
            return 0;
        }
        return TakeBytes(d);
    }

    [CheckOwnership]
    static int GuardThenMove([Owned] byte[] d)
    {
        if (d.Length == 0) throw new ArgumentException("empty");
        return TakeBytes(d);
    }

    [CheckOwnership]
    static int PoolPerPass(int n)
    {
        int t = 0;
        for (int i = 0; i < n; i++)
        {
            var b = ArrayPool<byte>.Shared.Rent(16);
            try
            {
                if (b[0] == 1) continue;
                t += b[1];
            }
            finally
            {
                ArrayPool<byte>.Shared.Return(b);
            }
        }
        return t;
    }

    [CheckOwnership]
    static int NestedFinally([Owned] byte[] d)
    {
        try
        {
            try
            {
                d[0] = 1;
            }
            finally
            {
                d[1] = 2;
            }
        }
        finally
        {
            d[2] = 3;
        }
        return TakeBytes(d);
    }

    [CheckOwnership]
    static int ReadAfterPoolReturn()
    {
        var b = ArrayPool<byte>.Shared.Rent(16);
        try
        {
            b[0] = 1;
        }
        finally
        {
            ArrayPool<byte>.Shared.Return(b);
        }
        return b[0];
    }

    [CheckOwnership]
    static void PoolReturnedTwice()
    {
        var b = ArrayPool<byte>.Shared.Rent(16);
        try
        {
            ArrayPool<byte>.Shared.Return(b);
        }
        finally
        {
            ArrayPool<byte>.Shared.Return(b);
        }
    }

    [CheckOwnership]
    static int SpanAfterPoolReturn()
    {
        var b = ArrayPool<byte>.Shared.Rent(16);
        var s = b.AsSpan(0, 4);
        ArrayPool<byte>.Shared.Return(b);
        return s[0];
    }
    // MakeBytes can throw after d has moved. Only that path is wrong.

    [CheckOwnership]
    static void MovedWhenInterrupted([Owned] byte[] d)
    {
        try
        {
            TakeBytes(d);
            d = MakeBytes();
        }
        finally
        {
            d[0] = 1;
        }
    }

    [CheckOwnership]
    static int CatchAfterMove([Owned] byte[] d)
    {
        try
        {
            return TakeBytes(d);
        }
        catch (Exception)
        {
            return d[0];
        }
    }

    [CheckOwnership]
    static int ReadAfterFinallyMove([Owned] byte[] d)
    {
        int n;
        try
        {
            n = d[0];
        }
        finally
        {
            TakeBytes(d);
        }
        return n + d[1];
    }

    [CheckOwnership]
    static int OuterFinallyAfterMove([Owned] byte[] d)
    {
        try
        {
            try
            {
                d[0] = 1;
            }
            finally
            {
                TakeBytes(d);
            }
        }
        finally
        {
            d[2] = 3;
        }
        return 0;
    }

    [CheckOwnership]
    static int FinallyMovesEachPass([Owned] byte[] d, int n)
    {
        for (int i = 0; i < n; i++)
        {
            try
            {
                if (i == 1) continue;
            }
            finally
            {
                TakeBytes(d);
            }
        }
        return 0;
    }

    [CheckOwnership]
    static int PoolReturnOfBorrow([Borrowed] byte[] d)
    {
        ArrayPool<byte>.Shared.Return(d);
        return 0;
    }
    static byte[] _kept;

    [CheckOwnership]
    static void FinallyPublishes([Owned] byte[] d)
    {
        try
        {
            d[0] = 1;
        }
        finally
        {
            _kept = d;
        }
    }
    // These stay open: the model cannot decide them.

    [CheckOwnership]
    static int FrameworkArrayMove(string p)
    {
        var b = File.ReadAllBytes(p);
        return TakeBytes(b);
    }

    [CheckOwnership]
    static int OwnerPassedToFramework([Owned] byte[] d)
    {
        var m = new MemoryStream(d);
        return TakeBytes(d);
    }

    [CheckOwnership]
    static int ExceptionFilter([Owned] byte[] d, bool f)
    {
        try
        {
            d[0] = 1;
        }
        catch (Exception) when (f)
        {
        }
        return TakeBytes(d);
    }

    [CheckOwnership]
    static int DisposedOnOnePath(string p, bool f)
    {
        var s = File.OpenRead(p);
        if (f) s.Dispose();
        return s.ReadByte();
    }

    [CheckOwnership]
    static int DisposedThroughAlias(string p)
    {
        var s = File.OpenRead(p);
        var t = s;
        t.Dispose();
        return s.ReadByte();
    }

    [CheckOwnership]
    static int DisposedTwice(string p)
    {
        using var s = File.OpenRead(p);
        int n = s.ReadByte();
        s.Dispose();
        return n;
    }

    [CheckOwnership]
    static int UsingPerPass(string p, int n)
    {
        int t = 0;
        for (int i = 0; i < n; i++)
        {
            using var s = File.OpenRead(p);
            t += s.ReadByte();
        }
        return t;
    }

    [CheckOwnership]
    static byte[] MemoryAfterDispose()
    {
        var m = new MemoryStream();
        m.WriteByte(1);
        m.Dispose();
        return m.ToArray();
    }

    [CheckOwnership]
    static int NestedUsing(string p)
    {
        using var s = File.OpenRead(p);
        using var r = new StreamReader(s);
        return r.Read();
    }

    [CheckOwnership]
    static int StreamClosedByReader(string p)
    {
        var s = File.OpenRead(p);
        var r = new StreamReader(s);
        r.Dispose();
        return s.ReadByte();
    }

    [CheckOwnership]
    static int TryCatchFinally(string p)
    {
        var s = File.OpenRead(p);
        try
        {
            return s.ReadByte();
        }
        catch (IOException)
        {
            return -1;
        }
        finally
        {
            s.Dispose();
        }
    }

    [CheckOwnership]
    static int UsingBesideArray()
    {
        var a = new byte[4];
        using var m = new MemoryStream();
        return a.Length + (int)m.Length;
    }

    static int ReadOne(Stream s) => s.ReadByte();
    static void CloseIt(Stream s) => s.Dispose();
    static void CloseLater(Stream s) => CloseIt(s);
    static Stream SameStream(Stream s) => s;
    static int CloseThenRead(Stream a, Stream b)
    {
        a.Dispose();
        return b.ReadByte();
    }

    [CheckOwnership]
    static int HelperReads(string p)
    {
        using var s = File.OpenRead(p);
        return ReadOne(s) + ReadOne(s);
    }

    [CheckOwnership]
    static int HelperReadsClosed(string p)
    {
        var s = File.OpenRead(p);
        s.Dispose();
        return ReadOne(s);
    }

    [CheckOwnership]
    static int ReadAfterHelperCloses(string p)
    {
        var s = File.OpenRead(p);
        CloseLater(s);
        return s.ReadByte();
    }

    [CheckOwnership]
    static int ReadHelperAlias(string p)
    {
        var s = File.OpenRead(p);
        var same = SameStream(s);
        s.Dispose();
        return same.ReadByte();
    }

    [CheckOwnership]
    static int SameStreamTwice(string p)
    {
        var s = File.OpenRead(p);
        return CloseThenRead(s, s);
    }

    sealed class Problem : Exception { public int Code; }
    static int TakeProblem([Owned] Problem p) => p.Code;

    // The catch block sees the same object under another name.
    [CheckOwnership]
    static int ThrowTracked([Owned] Problem p)
    {
        try
        {
            throw p;
        }
        catch (Problem same)
        {
            TakeProblem(p);
            return same.Code;
        }
    }

    // The loop starts with the try block and ends inside it.
    [CheckOwnership]
    static int LoopStartsTry(int n)
    {
        var a = new int[4];
        try
        {
            Span<int> s;
            do
            {
                s = a.AsSpan();
                s[0] = 1;
            }
            while (--n > 0);
            return s[0];
        }
        finally
        {
            Console.WriteLine("done");
        }
    }

    [CheckOwnership]
    static int RetryAfterMove([Owned] byte[] d)
    {
    again:
        try
        {
            return TakeBytes(d);
        }
        catch (IOException)
        {
            goto again;
        }
    }

    [CheckOwnership]
    static string WriterText()
    {
        var w = new StringWriter();
        w.Write("x");
        w.Dispose();
        return w.ToString();
    }

    // Legal, but not every property works on a closed stream.
    [CheckOwnership]
    static bool PropertyAfterDispose(string p)
    {
        var s = File.OpenRead(p);
        s.Dispose();
        return s.CanRead;
    }

    [CheckOwnership]
    static byte[] CopyOutOfUsing()
    {
        using var m = new MemoryStream();
        m.WriteByte(1);
        return m.ToArray();
    }

    // Copying links the streams, so either one may close the other.
    [CheckOwnership]
    static int ReadLinked(string p, string q)
    {
        var a = File.OpenRead(p);
        var b = File.OpenRead(q);
        a.CopyTo(b);
        a.Dispose();
        return b.ReadByte();
    }

    static int GiveCounter(Usings.Counter c) { using (c) return 1; }
    static int GiveOpen(Usings.Open c) { using (c) return 1; }

    [CheckOwnership]
    static int OwnDispose() => GiveCounter(null);

    // Any subclass can be behind this one.
    [CheckOwnership]
    static int UnknownDispose() => GiveOpen(null);

    [return: Owned]
    static byte[] SometimesNull(bool gone)
    {
        var b = new byte[4];
        if (gone) b = null;
        return b;
    }

    class Part { public int Size; }
    sealed class Wheel : Part { }

    [return: Owned]
    static Part CastOwner([Owned] Part p) => (Wheel)p;

    // Null for any other part.
    [return: Owned]
    static Part AsOwner([Owned] Part p) => p as Wheel;

    static FileStream OpenIt(string p) => File.OpenRead(p);
    static void UseInput(TextReader r) => Console.SetIn(r);

    [CheckOwnership]
    static int HelperMakesStream(string p)
    {
        using var s = OpenIt(p);
        return s.ReadByte();
    }

    [CheckOwnership]
    static int HelperMakesClosed(string p)
    {
        var s = OpenIt(p);
        s.Dispose();
        return s.ReadByte();
    }

    // Both names can stand for one reader.
    [CheckOwnership]
    static int ConsoleTwice()
    {
        var a = Console.In;
        var b = Console.In;
        a.Dispose();
        return b.Read();
    }

    [CheckOwnership]
    static int ConsoleInput()
    {
        var r = new StringReader("x");
        UseInput(r);
        r.Dispose();
        return Console.In.Read();
    }

    // Its Read closes it, which a call through Stream does not show.
    sealed class ClosesItself : Stream
    {
        public ClosesItself() { }
        public override bool CanRead => true;
        public override bool CanSeek => false;
        public override bool CanWrite => false;
        public override long Length => 0;
        public override long Position { get => 0; set { } }
        public override void Flush() { }
        public override int Read(byte[] b, int start, int count) { Dispose(); return 0; }
        public override long Seek(long offset, SeekOrigin origin) => 0;
        public override void SetLength(long value) { }
        public override void Write(byte[] b, int start, int count) { }
    }

    static int ReadTwice(Stream s)
    {
        s.ReadByte();
        return s.ReadByte();
    }

    static int ReadOwnStream() => ReadTwice(new ClosesItself());

    [CheckOwnership]
    static int OwnStream() => ReadOwnStream();

    [CheckOwnership]
    static int FrameworkStream(string p)
    {
        using var s = File.OpenRead(p);
        return ReadTwice(s);
    }

    // This writer leaves its stream open, so it still works.
    [CheckOwnership]
    static void WriterLeavesOpen()
    {
        var m = new MemoryStream();
        var w = new BinaryWriter(m, System.Text.Encoding.UTF8, true);
        w.Dispose();
        w.Write(1);
    }

    [CheckOwnership]
    static int NestedCleanup()
    {
        var b = ArrayPool<byte>.Shared.Rent(4);
        try
        {
            Console.WriteLine("work");
        }
        finally
        {
            try
            {
                Console.WriteLine("first");
            }
            finally
            {
                ArrayPool<byte>.Shared.Return(b);
            }
        }
        return 1;
    }

    // tests/run.sh also checks this one without optimization.
    [CheckOwnership]
    static int MadeLate()
    {
        byte[] b = null;
        try
        {
            Console.WriteLine("before");
            b = new byte[4];
            return 1;
        }
        finally
        {
            if (b != null) TakeBytes(b);
        }
    }

    // Working out the new size cannot throw after the return.
    [CheckOwnership]
    static int ReplaceReturned(int flags)
    {
        var b = ArrayPool<byte>.Shared.Rent(4);
        ArrayPool<byte>.Shared.Return(b);
        try
        {
            int size = flags & 1 | 2;
            b = null;
            return size;
        }
        finally
        {
            if (b != null) TakeBytes(b);
        }
    }

    class PlainStream : MemoryStream { public PlainStream() { } }

    // Reading it closes other streams.
    sealed class ClosesOthers : MemoryStream
    {
        public Stream Other;
        public static Stream Global;
        public ClosesOthers() { }
        public override int ReadByte()
        {
            Other?.Dispose();
            Global?.Dispose();
            return 0;
        }
    }

    sealed class ClosesWhenShown : Exception
    {
        public Stream Other;
        public ClosesWhenShown() { }
        public override string ToString() { Other?.Dispose(); return ""; }
    }

    static Stream MakePlain() => new PlainStream();
    static ClosesOthers MakeCloser() => new ClosesOthers();
    static ClosesWhenShown MakeProblem() => new ClosesWhenShown();
    static void KeepIn(ClosesOthers c, Stream s) => c.Other = s;
    static void KeepIn(ClosesWhenShown c, Stream s) => c.Other = s;
    static void KeepGlobal(Stream s) => ClosesOthers.Global = s;

    [CheckOwnership]
    static int OwnClassClosed()
    {
        var s = MakePlain();
        using (s) { }
        return s.ReadByte();
    }

    [CheckOwnership]
    static int OwnClassRead()
    {
        using var s = MakePlain();
        return s.ReadByte();
    }

    [CheckOwnership]
    static int ClosedThroughField()
    {
        var s = new MemoryStream();
        var c = MakeCloser();
        KeepIn(c, s);
        c.ReadByte();
        return s.ReadByte();
    }

    [CheckOwnership]
    static int ClosedThroughStatic()
    {
        var s = new MemoryStream();
        KeepGlobal(s);
        var c = MakeCloser();
        c.ReadByte();
        return s.ReadByte();
    }

    static int ShowInArray(ClosesWhenShown x, Stream s)
    {
        string.Concat(new object[] { x });
        return s.ReadByte();
    }

    [CheckOwnership]
    static int ClosedThroughArray()
    {
        var x = MakeProblem();
        var s = new MemoryStream();
        KeepIn(x, s);
        return ShowInArray(x, s);
    }

    static int ShowCaught(ClosesWhenShown x, Stream s)
    {
        try
        {
            throw x;
        }
        catch (Exception e)
        {
            e.ToString();
        }
        return s.ReadByte();
    }

    [CheckOwnership]
    static int ClosedThroughCatch()
    {
        var x = MakeProblem();
        var s = new MemoryStream();
        KeepIn(x, s);
        return ShowCaught(x, s);
    }

    [return: Owned]
    static byte[] PassBack([Owned] byte[] d) => d;

    // The order of the branches must not matter.
    [return: Owned]
    static byte[] PassNullLater(bool gone)
    {
        var b = new byte[4];
        if (gone) b = null;
        return PassBack(b);
    }

    [return: Owned]
    static byte[] PassNullFirst(bool made)
    {
        byte[] b = null;
        if (made) b = new byte[4];
        return PassBack(b);
    }

    [return: Owned]
    static byte[] FillNull(bool made)
    {
        byte[] b = null;
        if (made) b = new byte[4];
        return PassBack(b ?? new byte[2]);
    }

    [return: Owned]
    static byte[] IsArray([Owned] object o)
    {
        if (o is byte[] b) return b;
        return new byte[1];
    }

    [return: Owned]
    static byte[] StaleNullTest(bool clear)
    {
        byte[] b = new byte[4];
        bool present = b != null;
        if (clear) b = null;
        if (present) return PassBack(b);
        return new byte[1];
    }

    static void SetOne(out int n) => n = 1;
    static void Flip(ref bool flag) => flag = !flag;

    // An unassigned number is not known to be zero after an out call.
    [CheckOwnership]
    static int MoveAfterOut([Owned] byte[] d)
    {
        SetOne(out int n);
        if (n != 0) TakeBytes(d);
        return d[0];
    }

    [CheckOwnership]
    static int MoveAfterRef([Owned] byte[] d)
    {
        byte[] b = null;
        bool present = b != null;
        Flip(ref present);
        if (present) TakeBytes(d);
        return d[0];
    }

    [return: Owned]
    static byte[] FlippedNullTest(bool clear)
    {
        var b = new byte[4];
        if (clear) b = null;
        bool present = b != null;
        Flip(ref present);
        if (present) return PassBack(b);
        return new byte[1];
    }

    [CheckOwnership]
    static int MoveOrRead([Owned] byte[] d)
    {
        SetOne(out int n);
        if (n != 0) return TakeBytes(d);
        return d[0];
    }

    // A null array makes Return throw. On normal return the non-null
    // alternative has moved, including through any aliases.
    [CheckOwnership]
    static void ReturnMaybeRented(bool rent)
    {
        byte[] b = null;
        if (rent) b = ArrayPool<byte>.Shared.Rent(4);
        ArrayPool<byte>.Shared.Return(b);
    }

    [CheckOwnership]
    static int ReadAfterMaybeReturn(bool rent)
    {
        byte[] b = null;
        if (rent) b = ArrayPool<byte>.Shared.Rent(4);
        var alias = b;
        ArrayPool<byte>.Shared.Return(b);
        return alias[0];
    }

    [CheckOwnership]
    static void ReturnMaybeTwice(bool rent)
    {
        byte[] b = null;
        if (rent) b = ArrayPool<byte>.Shared.Rent(4);
        ArrayPool<byte>.Shared.Return(b);
        ArrayPool<byte>.Shared.Return(b);
    }

    [CheckOwnership]
    static int ReadAfterCaughtReturn(bool rent)
    {
        byte[] b = null;
        if (rent) b = ArrayPool<byte>.Shared.Rent(4);
        try { ArrayPool<byte>.Shared.Return(b); }
        catch (ArgumentNullException) { return 0; }
        return b[0];
    }

    [CheckOwnership]
    static void ReturnMaybeBorrowed([Borrowed] byte[] b, bool clear)
    {
        if (clear) b = null;
        ArrayPool<byte>.Shared.Return(b);
    }

    // Safe, but both arrays come from one Rent on different passes.
    [CheckOwnership]
    static int GrowRented(int n)
    {
        var b = ArrayPool<byte>.Shared.Rent(4);
        while (n-- > 0)
        {
            var larger = ArrayPool<byte>.Shared.Rent(8);
            larger[0] = b[0];
            ArrayPool<byte>.Shared.Return(b);
            b = larger;
        }
        int first = b[0];
        ArrayPool<byte>.Shared.Return(b);
        return first;
    }

    // Null tests do not decide anything in an arena method.
    [NoEscape]
    static string DeadBranchInScope(Arena arena)
    {
        string s = null;
        using (arena.OpenObjectScope())
        {
            var t = new string('a', 3);
            if (s != null) return t;
        }
        return s;
    }

    static object kept;

    // Objects made inside an arena scope die with it, the framework's too.
    [CheckOwnership]
    static void StreamInScope(Arena arena)
    {
        using var scope = arena.OpenObjectScope();
        kept = new MemoryStream();
    }

    [CheckOwnership]
    static int PoolAroundScope(Arena arena)
    {
        var b = ArrayPool<byte>.Shared.Rent(16);
        try
        {
            using var scope = arena.OpenObjectScope();
            return b.Length;
        }
        finally
        {
            ArrayPool<byte>.Shared.Return(b);
        }
    }

    [CheckOwnership]
    static int UsingAroundScope(Arena arena, Usings.Counter counter)
    {
        using (counter)
            using (arena.OpenObjectScope())
                return 1;
    }

    static int FirstRow(Arena arena, DbDataReader reader)
    {
        using var scope = arena.OpenObjectScope();
        return reader.GetString(0).Length;
    }

    // The object can be a reader of the program's own that keeps the row.
    [CheckOwnership]
    static int RowOfCastReader(Arena arena, object reader) => FirstRow(arena, (DbDataReader)reader);

    [CheckOwnership]
    static int RowOfReader(Arena arena, DbDataReader reader)
    {
        try
        {
            return FirstRow(arena, reader);
        }
        finally
        {
            reader.Dispose();
        }
    }

    [CheckOwnership]
    static int MoveAfterArithmetic([Owned] byte[] d, int n)
    {
        if (n + 1 != 0) TakeBytes(d);
        return d.Length;
    }
}
