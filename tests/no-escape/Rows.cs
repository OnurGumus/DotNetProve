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
    static void Unknown(Arena arena, DbDataReader reader)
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
