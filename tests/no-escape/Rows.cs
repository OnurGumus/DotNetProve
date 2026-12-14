using System;
using System.Data.Common;

// Only the call signatures are relevant. No database or arena runs here.
public struct Arena
{
    public ObjectScope OpenObjectScope() => default;
    public ref struct ObjectScope : IDisposable
    {
        public string CopyOut(string value) => throw new NotImplementedException();
        public void Dispose() { }
    }
}

static class Rows
{
    public sealed class Cache { public string Name; }
    static string saved;

    [NoEscape]
    static int Count(Arena arena, DbDataReader reader)
    {
        int total = 0;
        while (reader.Read())
        {
            using (arena.OpenObjectScope())
            {
                string name = reader.GetString(0);
                Console.WriteLine(name);
                total += name.Length;
            }
        }
        return total;
    }

    [NoEscape]
    static string KeepCopy(Arena arena, DbDataReader reader)
    {
        using var scope = arena.OpenObjectScope();
        return scope.CopyOut(reader.GetString(0));
    }

    [NoEscape]
    static string Reuse(Arena arena, string old)
    {
        using (arena.OpenObjectScope()) Console.WriteLine(old);
        using (arena.OpenObjectScope()) Console.WriteLine(new string('a', 3));
        return old;
    }

    [NoEscape]
    static string ReturnRow(Arena arena, DbDataReader reader)
    {
        using (arena.OpenObjectScope()) return reader.GetString(0);
    }

    [NoEscape]
    static void Publish(Arena arena, DbDataReader reader, Cache cache)
    {
        using (arena.OpenObjectScope()) cache.Name = reader.GetString(0);
    }

    [NoEscape]
    static void Save(Arena arena)
    {
        using (arena.OpenObjectScope()) saved = new string('x', 1);
    }

    [NoEscape]
    static void Store(Arena arena, object[] slots)
    {
        using (arena.OpenObjectScope()) slots[0] = new int[8];
    }

    [NoEscape]
    static int Branch(Arena arena, string text, bool replace)
    {
        using (arena.OpenObjectScope())
            if (replace) text = new string('b', 3);
        return text.Length;
    }

    [NoEscape]
    static void NextRow(Arena arena, DbDataReader reader)
    {
        string prior = null;
        while (reader.Read())
        {
            using (arena.OpenObjectScope())
            {
                Console.WriteLine(prior);
                prior = reader.GetString(0);
            }
        }
    }

    static void Retain(string s) => saved = s;

    [NoEscape]
    static void RetainInHelper(Arena arena, DbDataReader reader)
    {
        using (arena.OpenObjectScope()) Retain(reader.GetString(0));
    }

    [NoEscape]
    static void ManualDispose(Arena arena)
    {
        var scope = arena.OpenObjectScope();
        scope.Dispose();
    }

    [NoEscape]
    static int ReplaceEveryRow(Arena arena, DbDataReader reader)
    {
        int count = 0;
        string name;
        while (reader.Read())
        {
            using (arena.OpenObjectScope())
            {
                name = reader.GetString(0);
                if (name.Length == 0) continue;
                count++;
            }
        }
        return count;
    }

    [NoEscape]
    static void SaveCopy(Arena arena, DbDataReader reader)
    {
        using (var scope = arena.OpenObjectScope())
            saved = scope.CopyOut(reader.GetString(0));
    }

    [NoEscape]
    static void Reopened(Arena arena, DbDataReader reader)
    {
        string name;
        using (arena.OpenObjectScope()) name = reader.GetString(0);
        using (arena.OpenObjectScope()) Console.WriteLine(name);
    }

    [NoEscape]
    static void Nested(Arena arena)
    {
        using (arena.OpenObjectScope())
        using (arena.OpenObjectScope())
            Console.WriteLine("nested");
    }

    [NoEscape]
    static void EarlyDispose(Arena arena)
    {
        using var scope = arena.OpenObjectScope();
        scope.Dispose();
    }

    [NoEscape, NoAlloc]
    static void Combined(Arena arena)
    {
        using (arena.OpenObjectScope()) Console.WriteLine(new string('x', 1));
    }
}

// F# also calls these through a MemberReference in a separate assembly.
public static class RowHelpers
{
    static string saved;

    public static string Identity(string value) => value;
    public static int Measure(string value) => Identity(value).Length;
    public static void Remember(string value) => saved = value;
    public static void Forward(string value) => Remember(Identity(value));

    static string Name(DbDataReader reader) => reader.GetString(0);
    static string MakeLabel(string text) => "Name " + text;
    static void CreateAndStore() => Remember(new string('x', 2));
    static string Choose(string a, string b, bool first) => first ? a : b;

    [NoEscape]
    static int MeasureRows(Arena arena, DbDataReader reader)
    {
        int size = 0;
        while (reader.Read())
            using (arena.OpenObjectScope())
                size += Measure(Name(reader));
        return size;
    }

    [NoEscape]
    static string ForwardedReturn(Arena arena, DbDataReader reader)
    {
        using (arena.OpenObjectScope()) return Identity(Name(reader));
    }

    [NoEscape]
    static void ForwardedStore(Arena arena, DbDataReader reader)
    {
        using (arena.OpenObjectScope()) Forward(Name(reader));
    }

    [NoEscape]
    static string MixedReturn(Arena arena, string old, bool first)
    {
        using (arena.OpenObjectScope()) return Choose(old, MakeLabel(old), first);
    }

    [NoEscape]
    static void SeparateArguments(Arena arena, string old)
    {
        using (arena.OpenObjectScope())
        {
            Console.WriteLine(Identity(MakeLabel(old)));
            Remember(Identity(old));
        }
    }

    [NoEscape]
    static void DifferentAllocators(Arena arena)
    {
        CreateAndStore();
        using (arena.OpenObjectScope()) CreateAndStore();
    }

    [NoEscape]
    static void ForwardCopy(Arena arena, DbDataReader reader)
    {
        using var scope = arena.OpenObjectScope();
        Forward(scope.CopyOut(Name(reader)));
    }

    sealed class Sink
    {
        string name;
        public int Measure(string value) => value.Length;
        public void Save(string value) => name = value;
    }

    [NoEscape]
    static int InstanceRead(Arena arena, Sink sink, DbDataReader reader)
    {
        using (arena.OpenObjectScope()) return sink.Measure(Name(reader));
    }

    [NoEscape]
    static void InstanceWrite(Arena arena, Sink sink, DbDataReader reader)
    {
        using (arena.OpenObjectScope()) sink.Save(Name(reader));
    }

    class OpenSink
    {
        public virtual void Write(string text) { }
    }

    [NoEscape]
    static void OpenDispatch(Arena arena, OpenSink sink, DbDataReader reader)
    {
        using (arena.OpenObjectScope()) sink.Write(Name(reader));
    }

    // Mutually recursive calls must propagate the return to the caller.
    static string Left(string value, int n) => Right(value, n - 1);
    static string Right(string value, int n) => n <= 0 ? value : Left(value, n);

    [NoEscape]
    static int RecursiveRead(Arena arena, DbDataReader reader, int n)
    {
        using (arena.OpenObjectScope()) return Left(Name(reader), n).Length;
    }

    [NoEscape]
    static void RecursiveWrite(Arena arena, DbDataReader reader, int n)
    {
        using (arena.OpenObjectScope()) Remember(Left(Name(reader), n));
    }

    // The first result is outer. Only the recursive branch returns the
    // row, which must also reach a caller already checked with that result.
    static string Swap(string first, string second, int n) =>
        n <= 0 ? first : Swap(second, first, n - 1);

    [NoEscape]
    static void LaterReturn(Arena arena, DbDataReader reader, int n)
    {
        using (arena.OpenObjectScope()) Remember(Swap("old", Name(reader), n));
    }

    static string ScopedName(Arena arena, DbDataReader reader)
    {
        using (arena.OpenObjectScope()) return Name(reader);
    }

    [NoEscape]
    static int ReadExpiredInHelper(Arena arena, DbDataReader reader) => ScopedName(arena, reader).Length;

    static string ScopedCopy(Arena arena, DbDataReader reader)
    {
        using var scope = arena.OpenObjectScope();
        return scope.CopyOut(Name(reader));
    }

    [NoEscape]
    static string ScopeInHelper(Arena arena, DbDataReader reader) => ScopedCopy(arena, reader);

    [NoEscape]
    static string NestedInHelper(Arena arena, DbDataReader reader)
    {
        using (arena.OpenObjectScope()) return ScopedCopy(arena, reader);
    }

    static void Advance(DbDataReader reader) => reader.Read();

    [NoEscape]
    static void AdvanceInScope(Arena arena, DbDataReader reader)
    {
        using (arena.OpenObjectScope()) Advance(reader);
    }
}
