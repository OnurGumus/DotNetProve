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

    // Another assembly that is read has a class of this name.
    [NoEscape]
    static int NameTwice(Arena arena, DbDataReader reader, List<SameName> readers)
    {
        using var scope = arena.OpenObjectScope();
        return reader.GetString(0).Length;
    }

    // Only the assembly itself shows which class this is.
    [NoEscape]
    static int GivenSealed(Arena arena, DbDataReader reader, Counter counter)
    {
        using (counter)
        using (arena.OpenObjectScope())
            return reader.GetString(0).Length;
    }

    [NoEscape]
    static int PlainSealed(Arena arena, DbDataReader reader)
    {
        using (new Counter())
        using (arena.OpenObjectScope())
            return reader.GetString(0).Length;
    }

    [NoEscape]
    static int PlainInherited(Arena arena, DbDataReader reader)
    {
        using (new Subtotal())
        using (arena.OpenObjectScope())
            return reader.GetString(0).Length;
    }

    // .NET's own base class, named through one of its many small assemblies.
    [NoEscape]
    static int PlainListener(Arena arena, DbDataReader reader, Listener listener)
    {
        using (listener)
        using (arena.OpenObjectScope())
            return reader.GetString(0).Length;
    }

    // Old forwards the base class of Options to New.
    [NoEscape]
    static int PlainMoved(Arena arena, DbDataReader reader, Options options)
    {
        using var scope = arena.OpenObjectScope();
        return reader.GetString(0).Length;
    }

    // Old forwards this base class to an assembly that isn't there, and Names
    // has a class of that name.
    [NoEscape]
    static int MovedAway(Arena arena, DbDataReader reader, Worker worker)
    {
        using var scope = arena.OpenObjectScope();
        return reader.GetString(0).Length;
    }

    // .NET's class. Another library has a copy of its own.
    [NoEscape]
    static int PlainCopied(Arena arena, DbDataReader reader, PriorityQueue<int, int> queue)
    {
        using var scope = arena.OpenObjectScope();
        return reader.GetString(0).Length;
    }

    // The same for a class that has a Dispose, but doesn't say what using calls.
    [NoEscape]
    static void DecidedElsewhere(Arena arena)
    {
        using var scope = arena.OpenObjectScope();
        using (new Screen()) { }
    }

    // A class with a built-in type's name. Another assembly has one, too.
    [NoEscape]
    static int BuiltInName(Arena arena, DbDataReader reader, Single mine)
    {
        using var scope = arena.OpenObjectScope();
        return reader.GetString(0).Length;
    }

    // Its Dispose comes from the assembly the checker never gets, not from
    // the class of the same name below.
    [NoEscape]
    static void InheritedElsewhere(Arena arena)
    {
        using var scope = arena.OpenObjectScope();
        using (new Handle()) { }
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

public class Resource : IDisposable { public void Dispose() { } }
public class Device : IDisposable { public virtual void Dispose() { } }
public abstract class Single : KeptReader;
public sealed class Listener : System.Diagnostics.Tracing.EventListener
{
    bool closed;
    public override void Dispose() => closed = true;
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
