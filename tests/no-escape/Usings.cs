using System;
using System.Data.Common;

// A using of an ordinary object, in, around and beside an object scope.
// Its Dispose is followed on every way out of the block.
public static class Usings
{
    public sealed class Counter : IDisposable
    {
        int rows;
        public Counter() { rows = 1; }
        public int Add(string text) { rows += 1; return text.Length; }
        public void Dispose() { rows = 0; }
    }

    // Its Dispose keeps the object, which only its own row may do.
    public sealed class Pooled : IDisposable
    {
        static Pooled free;
        void IDisposable.Dispose() => free = this;
        public void Dispose() { }
    }

    public class Open : IDisposable { public virtual void Dispose() { } }
    public sealed class Closed : Open
    {
        static object last;
        public override void Dispose() => last = this;
    }

    public sealed class Registered
    {
        static Registered newest;
        public Registered() => newest = this;
    }

    // A null has no Dispose, so the code after its using still runs.
    public sealed class Endless : IDisposable { public void Dispose() { while (true) { } } }
    public sealed class Refused : Exception { }

    static string saved;

    [NoEscape]
    static int CloseReader(Arena arena, DbDataReader reader)
    {
        int total = 0;
        using (reader)
            while (reader.Read())
                using (arena.OpenObjectScope())
                    total += reader.GetString(0).Length;
        return total;
    }

    [NoEscape]
    static int CountInRow(Arena arena, DbDataReader reader)
    {
        using var scope = arena.OpenObjectScope();
        using var counter = new Counter();
        return counter.Add(reader.GetString(0));
    }

    // Three ways out, through one, two or no inner blocks.
    [NoEscape]
    static int LeaveEarly(Arena arena, DbDataReader reader, bool skip)
    {
        using var scope = arena.OpenObjectScope();
        using var outer = new Counter();
        if (skip) return 0;
        string name;
        using (var inner = new Counter())
        {
            name = reader.GetString(0);
            if (inner.Add(name) == 0) return -1;
        }
        return outer.Add(name);
    }

    [NoEscape]
    static int KeepOpenOutside(Arena arena)
    {
        // The pooled object is not from the row, so keeping it is fine.
        using var pooled = new Pooled();
        using (arena.OpenObjectScope()) return new string('x', 3).Length;
    }

    [NoEscape]
    static void DisposeKeepsRow(Arena arena)
    {
        using var scope = arena.OpenObjectScope();
        using var pooled = new Pooled();
    }

    // The object's own class overrides Dispose, although the local is an Open.
    [NoEscape]
    static void OverrideKeepsRow(Arena arena)
    {
        using var scope = arena.OpenObjectScope();
        using Open open = new Closed();
    }

    [NoEscape]
    static void DisposeAfterScope(Arena arena)
    {
        Counter counter;
        using (arena.OpenObjectScope()) counter = new Counter();
        using (counter) { }
    }

    [NoEscape]
    static string LeaveEarlyWithRow(Arena arena, DbDataReader reader, bool early)
    {
        using var scope = arena.OpenObjectScope();
        using (new Counter())
            if (early) return reader.GetString(0);
        return null;
    }

    [NoEscape]
    static void SaveInside(Arena arena, DbDataReader reader)
    {
        using var scope = arena.OpenObjectScope();
        using (new Counter()) saved = reader.GetString(0);
    }

    [NoEscape]
    static void ConstructorKeepsRow(Arena arena)
    {
        using var scope = arena.OpenObjectScope();
        new Registered();
    }

    [NoEscape]
    static string AfterNull(Arena arena, DbDataReader reader, Endless none)
    {
        using var scope = arena.OpenObjectScope();
        using (none) { }
        return reader.GetString(0);
    }

    // The exception is from the row, and its handler runs after the scope.
    [NoEscape]
    static void ThrowRow(Arena arena, bool refuse)
    {
        using var scope = arena.OpenObjectScope();
        if (refuse) throw new Refused();
    }

    // Two rows in turn: the counter of the first is gone in the second.
    [NoEscape]
    static int UseEarlierCounter(Arena arena)
    {
        int total = 0;
        Counter last = null;
        for (int i = 0; i < 2; i++)
        {
            using var scope = arena.OpenObjectScope();
            if (last != null) using (last) total++;
            last = new Counter();
        }
        return total;
    }

    // A class of the program's own, with the name of a trusted reader.
    [NoEscape]
    static void ReaderName(Arena arena)
    {
        using var scope = arena.OpenObjectScope();
        using var reader = new Npgsql.NpgsqlDataReader();
    }

    // Declared as a reader, but its own class says what Dispose does.
    [NoEscape]
    static void OwnReader(Arena arena)
    {
        using var scope = arena.OpenObjectScope();
        using DbDataReader reader = new KeepingReader();
    }

    static DbDataReader MakeReader() => new KeepingReader();

    // The variable doesn't show the class, and neither would a parameter.
    [NoEscape]
    static void HiddenReader(Arena arena)
    {
        using var scope = arena.OpenObjectScope();
        using DbDataReader reader = MakeReader();
    }

    // Made before the scope, but what its GetString makes is in the row.
    [NoEscape]
    static int ReadEarlierReader(Arena arena)
    {
        DbDataReader reader = MakeReader();
        using var scope = arena.OpenObjectScope();
        return reader.GetString(0).Length;
    }

    // The call names DbDataReader::GetString, but the class is known.
    [NoEscape]
    static int ReadGivenReader(Arena arena, KeepingReader reader)
    {
        using (reader)
        using (arena.OpenObjectScope())
            return reader.GetString(0).Length;
    }

    [NoEscape]
    static int ReadThroughHelper(Arena arena, KeepingReader reader)
    {
        using var scope = arena.OpenObjectScope();
        return Same(reader).GetString(0).Length;
    }

    static KeepingReader Same(KeepingReader reader) => reader;

    [NoEscape]
    static int ReadOwnReader(Arena arena)
    {
        using var scope = arena.OpenObjectScope();
        return new Npgsql.NpgsqlDataReader().GetString(0).Length;
    }

    [NoEscape]
    static int ReadHiddenReader(Arena arena)
    {
        using var scope = arena.OpenObjectScope();
        return MakeReader().GetString(0).Length;
    }

    // Nobody can say which Dispose this runs.
    [NoEscape]
    static void AnyDispose(Arena arena, Open open)
    {
        using var scope = arena.OpenObjectScope();
        using (open) { }
    }

    [NoEscape]
    static void EitherObject(Arena arena, bool closed)
    {
        using var scope = arena.OpenObjectScope();
        using (closed ? new Closed() : new Open()) { }
    }

    // A finally of the program's own can do anything, on any path.
    [NoEscape]
    static void OwnFinally(Arena arena, DbDataReader reader)
    {
        using var scope = arena.OpenObjectScope();
        string name = null;
        try { name = reader.GetString(0); }
        finally { saved = name; }
    }

    // The block could dispose another object than the one it began with.
    [NoEscape]
    static void ReplacedObject(Arena arena)
    {
        using var scope = arena.OpenObjectScope();
        IDisposable held = new Counter();
        try { held = new Pooled(); }
        finally { if (held != null) held.Dispose(); }
    }
}

public sealed class KeepingReader : DbDataReader, IDisposable
{
    static object last;
    void IDisposable.Dispose() => last = this;
    public override bool GetBoolean(int ordinal) => default;
    public override byte GetByte(int ordinal) => default;
    public override char GetChar(int ordinal) => default;
    public override string GetDataTypeName(int ordinal) => default;
    public override DateTime GetDateTime(int ordinal) => default;
    public override decimal GetDecimal(int ordinal) => default;
    public override double GetDouble(int ordinal) => default;
    public override Type GetFieldType(int ordinal) => default;
    public override float GetFloat(int ordinal) => default;
    public override Guid GetGuid(int ordinal) => default;
    public override short GetInt16(int ordinal) => default;
    public override int GetInt32(int ordinal) => default;
    public override long GetInt64(int ordinal) => default;
    public override string GetName(int ordinal) => default;
    public override string GetString(int ordinal)
    {
        var text = new string('x', 3);
        last = text;
        return text;
    }
    public override object GetValue(int ordinal) => default;
    public override bool IsDBNull(int ordinal) => default;
    public override int Depth => default;
    public override int FieldCount => default;
    public override bool HasRows => default;
    public override bool IsClosed => default;
    public override int RecordsAffected => default;
    public override object this[int ordinal] => default;
    public override object this[string name] => default;
    public override bool NextResult() => default;
    public override bool Read() => default;
    public override int GetOrdinal(string name) => default;
    public override int GetValues(object[] values) => default;
    public override System.Collections.IEnumerator GetEnumerator() => default;
    public override long GetBytes(int ordinal, long from, byte[] buffer, int at, int length) => default;
    public override long GetChars(int ordinal, long from, char[] buffer, int at, int length) => default;
}

namespace Npgsql
{
    public sealed class NpgsqlDataReader : IDisposable
    {
        static object pool;
        public string GetString(int ordinal)
        {
            pool = this;
            return "";
        }
        public void Dispose() => pool = this;
    }
}
