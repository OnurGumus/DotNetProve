using System;
using System.Collections.Generic;
using System.Data.Common;

// How a method can get a reader class of the program's own without naming
// it in a call. Only the Plain methods may be proved.
public static class Specs
{
    [NoEscape]
    static int PlainStandard(Arena arena, DbDataReader reader)
    {
        using var scope = arena.OpenObjectScope();
        return Names.First(reader).Length;
    }

    [NoEscape]
    static int PlainUsing(Arena arena, DbDataReader reader, List<string> unused)
    {
        using (reader)
        using (arena.OpenObjectScope())
            return reader.GetString(0).Length;
    }

    // Classes that name themselves, or pass on their own type parameter.
    [NoEscape]
    static unsafe int PlainClasses(Arena arena, DbDataReader reader, Order order, Page<int> page, void* tag)
    {
        using var scope = arena.OpenObjectScope();
        return reader.GetString(0).Length + order.Id + page.Size;
    }

    [NoEscape]
    static int PlainParameter<T, TSelf>(Arena arena, DbDataReader reader, T state, List<TSelf> all)
        where TSelf : IComparable<TSelf>
    {
        using var scope = arena.OpenObjectScope();
        return reader.GetString(0).Length;
    }

    // Its own reader class doesn't matter where no rows are read.
    static int PlainReader([Borrowed] int[] counts, KeptHere reader) => counts[0];

    [NoEscape]
    static int InPage(Arena arena, DbDataReader reader, Page<KeptReader> page)
    {
        using var scope = arena.OpenObjectScope();
        return reader.GetString(0).Length;
    }

    [NoEscape]
    static int NotLoaded(Arena arena, KeptReader reader)
    {
        using var scope = arena.OpenObjectScope();
        using DbDataReader plain = reader;
        return plain.GetString(0).Length;
    }

    [NoEscape]
    static int TypeParameter<T>(Arena arena, T reader) where T : KeptReader
    {
        using var scope = arena.OpenObjectScope();
        return reader.GetString(0).Length;
    }

    [NoEscape]
    static int IndirectParameter<T, TBase>(Arena arena, T reader) where T : TBase where TBase : KeptReader
    {
        using var scope = arena.OpenObjectScope();
        return reader.GetString(0).Length;
    }

    [NoEscape]
    static int InList(Arena arena, DbDataReader reader, List<KeptReader> readers)
    {
        using var scope = arena.OpenObjectScope();
        return reader.GetString(0).Length;
    }

    [NoEscape]
    static int InOwnList(Arena arena, [Borrowed] Readers readers, DbDataReader other)
    {
        using (other)
        using (arena.OpenObjectScope())
            return readers[0].GetString(0).Length;
    }

    // An unknown class doesn't matter where no rows are read.
    static int PlainField([Borrowed] Packet packet) => packet.Data.Count;

    [NoEscape]
    static int DerivedHere(Arena arena, KeptHere reader)
    {
        using var scope = arena.OpenObjectScope();
        return reader.GetString(0).Length;
    }
}

public abstract class KeptHere : KeptReader;
public class Entity<T>;
public sealed class Order : Entity<Order> { public int Id; }
public class PageBase<T>;
public sealed class Page<T> : PageBase<T> { public int Size; }
public class Readers : List<KeptReader>;
public sealed class Buffer : KeptBase { public int Count; }
public sealed class Packet { public Buffer Data; }

file abstract class KeptInFile : DbDataReader
{
    static object last;
    public override string GetString(int ordinal)
    {
        var text = new string('x', 3);
        last = text;
        return text;
    }
}

file static class InFile
{
    [NoEscape]
    static int FileLocal(Arena arena, KeptInFile reader)
    {
        using DbDataReader plain = reader;
        using var scope = arena.OpenObjectScope();
        return plain.GetString(0).Length;
    }
}
