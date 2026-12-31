using System.Diagnostics.Contracts;
using System;
using System.Data.Common;

// Model only the API surface, as in tests/no-escape.
public struct Arena
{
    public ObjectScope OpenObjectScope() => default;
    public ref struct ObjectScope : IDisposable
    {
        public void Dispose() { }
        public string CopyOut(string value) => throw new NotImplementedException();
    }
}

public sealed class Examples
{
    public int GetItem(int[] items, int index) => items[index];
    public static int Length(string value) => value.Length;
    public static int Divide(int n) => 100 / n;
#if CONTRACTS_FULL
    [NoThrow]
#endif
    public static int SafeDivide(int n) => n == 0 ? 0 : 100 / n;
    public static int RejectZero(int n) => n == 0 ? throw new ArgumentException() : n;
    public static int DivideEither(int x, int y) => x / y;
    public static int CatchZero(int x, int y)
    {
        try { return x / y; }
        catch (DivideByZeroException) { return 0; }
    }
    public static int CatchAll(int x, int y)
    {
        try { return x / y; }
        catch (ArithmeticException) { return 0; }
    }
    public static int DivideNonZero(int x, int y) => y == 0 ? 0 : x / y;
    public static void CheckName(string name) => ArgumentException.ThrowIfNullOrEmpty(name);
    public static void AliasExit(int[] first, int[] second)
    {
        if (first == null || second == null) return;
        if (first == second) throw new ArgumentException();
        throw new InvalidOperationException();
    }
    public static int UnsupportedExit(int n)
    {
        if (n == 0) throw new ArgumentException();
        Environment.FailFast("abort");
        return n;
    }
    public static int Narrow(nint n) => checked((int)n);
    public static int GoodCaller() => Divide(5);
    public static int UnsafeDivide(int n) => 50 / n;
    public static int BadCaller() => UnsafeDivide(0);
    public static int Identity(int n) => n;
    public static bool CanApprove(bool reviewer, bool ownRequest) => reviewer && !ownRequest;
    public static bool DenyAll(bool reviewer) => false;
    public static bool Either(bool reviewer, bool admin) => reviewer || admin;
    public static int[] Allocate() => new int[3];
    static int saved;
    public static void Store(int n) => saved = n;

    public static string Keep(Arena arena, DbDataReader reader)
    {
        using var row = arena.OpenObjectScope();
        return row.CopyOut(reader.GetString(0));
    }

    public static string Escape(Arena arena, DbDataReader reader)
    {
        using var row = arena.OpenObjectScope();
        return reader.GetString(0);
    }
}

public sealed class Updates
{
    public static void Write(int[] values, int i)
    {
        values[i] = 1;
    }

    // The extra reference type puts these outside the solver's inference templates.
    public int DivideAndAdd(Updates other, int divisor, int offset)
        => checked(other.Value + offset / divisor);

    public int Add(Updates other, int x, int y) => checked(x + y) + other.Value;
    public int Value;
}

#nullable enable
public sealed class Annotated
{
    public int AtRequired(int[] items, int index) => items[index];
    public int AtOptional(int[]? items, int index) => items![index];
    public int AtAllowed([System.Diagnostics.CodeAnalysis.AllowNull] int[] items, int index) => items![index];

    // Reference parameters force the advisory IL path. Include the receiver
    // so the IL argument numbers differ from the metadata sequence numbers.
    public int ReadRequired(Updates other, int[] items, int index) => other.Value + items[index];
    public int ReadOptional(Updates other, int[]? items, int index) => other.Value + items![index];
    public int ReadAllowed(Updates other, [System.Diagnostics.CodeAnalysis.AllowNull] int[] items, int index)
        => other.Value + items![index];
}

public static class Relations
{
    public static bool Before(int first, int last) => first < last;
    public static int Size(int[] items) => items.Length;
    public static int Window(string text, int start, int count) => text.Substring(start, count).Length;
    public static int Ranked(int x) => x < 0 ? -2 : x > 0 ? 2 : 0;
    public static int Clamp(int value, int low, int high) => Math.Clamp(value, low, high);
    public static int Shadowed(System.Collections.Generic.List<int> items, int Contract) => items[Contract];
    public static int ShadowedRecursion(int Contract) => Contract > 0 ? 1 + ShadowedRecursion(Contract - 1) : 0;
    public static int FromList(System.Collections.Generic.List<int> items, int position) => items[position];
    public static int CountOf(System.Collections.Generic.List<int> items) => items.Count;
    public static int Forward(System.Collections.Generic.List<int> xs, int offset) => FromList(xs, offset);
    public static int CheckedSize(int start, int end)
    {
        if (start < 0) throw new ArgumentOutOfRangeException(nameof(start));
        if (end < start) throw new ArgumentException(nameof(end));
        return end - start;
    }

    public static int[] Reserve(int capacity) => new int[capacity];
    public static int Bucket(Updates context, int seed) => (context.Value + seed) & 15;
}

public static class Calls
{
    public static int Take(int from, int to)
    {
        Contract.Requires(from >= 3);
        Contract.Requires(from <= to);
        return to;
    }
    public static int Mapped(int upper, int lower) => Take(lower, upper);
    public static void Check(int min, int max) => ArgumentOutOfRangeException.ThrowIfGreaterThan(min, max);
    public static int Guarded(string text) => text.Length > 3 ? text[3] : 0;
    public static int GuardedWrapper(string text) => Guarded(text);
}

public static class Collections
{
    public static void Copy(byte[] src, byte[] dst, int size) => Array.Copy(src, dst, size);
    public static void Drop(System.Collections.Generic.List<int> items, int offset, int count)
        => items.RemoveRange(offset, count);
    public static int Maybe(Updates context, int x) => x == 0 ? context.Value : x & 7;
    public static string WithoutPrefix(string text) => text.StartsWith("xyz") ? text[3..] : text;
    public static int GuardedIndex(Updates ctx, int[] values, int i)
        => i >= 0 && i < values.Length ? values[i] : ctx.Value;
}

public interface IDivisor
{
    int ViaInterface(int n);
}

public abstract class BaseDivisor
{
    public abstract int ViaBase(int n);
}

public sealed class Dispatch : BaseDivisor, IDivisor
{
    public int ViaInterface(int n) => 100 / n;
    public override int ViaBase(int n) => 100 / n;
    public static int ThroughInterface(IDivisor value) => value.ViaInterface(0);
    public static int ThroughBase(BaseDivisor value) => value.ViaBase(0);
}

#if CONTRACTS_FULL
sealed class NoThrowAttribute : Attribute;

[ContractClass(typeof(QuoteContract))]
public interface IQuote
{
    int Quote(int amount);
}

[ContractClassFor(typeof(IQuote))]
public abstract class QuoteContract : IQuote
{
    public int Quote(int amount)
    {
        Contract.Requires(amount >= 0);
        return default;
    }
}

// Zero is allowed through IQuote. Discovery must check this caller before
// suggesting a guard for its helper, even under --only DivideAmount.
public sealed class Quoter : IQuote
{
    public static int DivideAmount(int amount) => 100 / amount;
    public int Quote(int amount) => DivideAmount(amount);
}
#endif
