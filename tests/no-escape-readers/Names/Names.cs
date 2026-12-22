using System;
using System.Data.Common;

// A .NET Standard library names DbDataReader through the netstandard facade.
public static class Names
{
    public static string First(DbDataReader reader) => reader.GetString(0);
}

// The specs mean the reader class of this name, in the assembly the checker
// never gets. This one says nothing about it.
internal sealed class SameName { }
internal sealed class Single { }
internal class Lost { }

public sealed class Counter : IDisposable
{
    public int Count;
    public void Dispose() => Count = 0;
}

public class Total : IDisposable
{
    public int Sum;
    public virtual void Dispose() => Sum = 0;
}

public sealed class Subtotal : Total { }

namespace System.Collections.Generic
{
    // A library's own copy, for a .NET without this class.
    internal class PriorityQueue<TElement, TPriority> { }
}
