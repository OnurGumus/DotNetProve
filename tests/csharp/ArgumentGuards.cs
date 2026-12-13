using System;
using System.Diagnostics.Contracts;
using System.Linq;

static class ArgumentGuards
{
    // Discovered without a contract or proof attribute.
    static void MovePaths(string source, string destination)
    {
        ArgumentException.ThrowIfNullOrEmpty(source);
        ArgumentException.ThrowIfNullOrEmpty(destination);
        Contract.Assert(source.Length > 0 && destination.Length > 0);
    }

    [Prove]
    static void ValidPaths(string source, string destination)
    {
        if (!string.IsNullOrEmpty(source) && !string.IsNullOrEmpty(destination))
            MovePaths(source, destination);
    }

    [ProveFails("breaks the Requires of ArgumentGuards::MovePaths")]
    static void NullSource() => MovePaths(null, "to");

    [ProveFails("breaks the Requires of ArgumentGuards::MovePaths")]
    static void EmptyDestination() => MovePaths("from", "");

    static int CheckedLength(string path)
    {
        Contract.Requires(!string.IsNullOrEmpty(path));
        Contract.Ensures(Contract.Result<int>() > 0);
        ArgumentException.ThrowIfNullOrEmpty(path);
        return path.Length;
    }

    [Prove]
    static bool GoodPath() => CheckedLength("a") > 0;

    [ProveFails("breaks the Requires of ArgumentGuards::CheckedLength")]
    static int BadPath() => CheckedLength("");

    [ProveFails("throws in System.ArgumentException::ThrowIfNullOrEmpty")]
    static void WeakRequires(string path)
    {
        Contract.Requires(path != null);
        ArgumentException.ThrowIfNullOrEmpty(path);
    }

    static int BufferLength(byte[] buffer)
    {
        ArgumentNullException.ThrowIfNull(buffer);
        Contract.Ensures(Contract.Result<int>() >= 0);
        return buffer.Length;
    }

    [ProveFails("breaks the Requires of ArgumentGuards::BufferLength")]
    static int MissingBuffer() => BufferLength(null);

    static long Divide(long divisor)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(divisor);
        ArgumentOutOfRangeException.ThrowIfZero(divisor);
        Contract.Ensures(Contract.Result<long>() >= 0);
        return 100L / divisor;
    }

    [ProveFails("breaks the Requires of ArgumentGuards::Divide")]
    static long NegativeDivisor() => Divide(-1);

    [ProveFails("breaks the Requires of ArgumentGuards::Divide")]
    static long ZeroDivisor() => Divide(0);

    [ProveFails("returns false")]
    static bool UnsignedHighBit(uint n)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(n);
        return n != uint.MaxValue;
    }

    [ProveFails("throws in System.ArgumentOutOfRangeException::ThrowIfZero")]
    static void ComputedGuard(int n) => ArgumentOutOfRangeException.ThrowIfZero(n - 1);

    [ProveFails("throws in System.ArgumentNullException::ThrowIfNull")]
    static void ConditionalGuard(string path, bool check)
    {
        if (check) ArgumentNullException.ThrowIfNull(path);
    }

    sealed class Cell { public int Value; }

    static void CheckCell(Cell cell) => ArgumentNullException.ThrowIfNull(cell);

    [Pure, Prove]
    static bool GuardDoesNotWrite(Cell cell)
    {
        if (cell == null) return true;
        int before = cell.Value;
        CheckCell(cell);
        return cell.Value == before;
    }

    static void ResetGuardedCell(Cell cell)
    {
        ArgumentNullException.ThrowIfNull(cell);
        cell.Value = 0;
    }

    [Prove]
    static bool GuardedWriteIsLocal()
    {
        var other = new Cell { Value = 42 };
        ResetGuardedCell(new Cell());
        return other.Value == 42;
    }

    [ProveFails("returns false")]
    static bool GuardedWriteIsVisible()
    {
        var cell = new Cell { Value = 42 };
        ResetGuardedCell(cell);
        return cell.Value == 42;
    }

    static bool ValidIndex(int i)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(i);
        return i >= 0;
    }

    [Prove]
    static bool SafeGuardedCallback() => Contract.ForAll(0, 3, new Predicate<int>(ValidIndex));

    [ProveFails("throws in System.ArgumentOutOfRangeException::ThrowIfNegative")]
    static void UnsafeGuardedCallback() => Contract.ForAll(-1, 3, new Predicate<int>(ValidIndex));

    [Prove]
    static bool GuardAfterMatch() => new[] { 0, -1 }.Any(new Func<int, bool>(ValidIndex));

    [ProveFails("throws in System.ArgumentOutOfRangeException::ThrowIfNegative")]
    static bool GuardBeforeMatch() => new[] { -1, 0 }.Any(new Func<int, bool>(ValidIndex));
}
