using System;

sealed class ProveAttribute : Attribute { }
sealed class ProveFailsAttribute : Attribute
{
    public ProveFailsAttribute(string reason) { }
}

static class Regions
{
    [Prove]
    static bool BoundsHandler(int index)
    {
        try { return (new int[1])[index] == 0 && index == 0; }
        catch (IndexOutOfRangeException) { return index != 0; }
    }

    [ProveFails("returns false")]
    static bool WrongIndex(int index)
    {
        try { return (new int[1])[index] == 0; }
        catch (IndexOutOfRangeException) { return index != 27; }
    }

    static void Reject() => throw new ArgumentNullException();

    [Prove]
    static bool WriteBeforeThrow(int input)
    {
        int saved = 1;
        try
        {
            saved = input;
            if (input < 0) Reject();
            saved = 0;
        }
        catch (DivideByZeroException) { return false; }
        catch (ArgumentException) { return saved == input && input < 0; }
        return saved == 0 && input >= 0;
    }

    [ProveFails("returns false")]
    static bool LostWrite(int input)
    {
        int saved = 1;
        try
        {
            saved = input;
            if (input == 42) Reject();
        }
        catch (ArgumentNullException) { return saved == 1; }
        return true;
    }

    [Prove]
    static bool NestedFinally(int n)
    {
        int count = 0;
        try
        {
            try
            {
                count = 1;
                if (n == 0) Reject();
            }
            catch (ArgumentException) { count = 2; throw; }
            finally { count += 3; }
        }
        catch (ArgumentNullException) { return count == 5 && n == 0; }
        return count == 4 && n != 0;
    }

    [ProveFails("returns false")]
    static bool WrongFinally(int n)
    {
        int count = 0;
        try
        {
            try { if (n == 8) Reject(); }
            finally { count++; }
        }
        catch (ArgumentException) { return count == 0; }
        return count == 1;
    }

    [ProveFails("returns false")]
    static bool WrongRethrow(int n)
    {
        try
        {
            try { if (n == 9) Reject(); }
            catch (ArgumentException) { throw; }
        }
        catch (ArgumentNullException) { return false; }
        return true;
    }

    [NoThrow]
    static void Handled(int index)
    {
        try { _ = (new int[1])[index]; }
        catch (IndexOutOfRangeException) { }
    }

    [NoThrow, ProveFails("System.IndexOutOfRangeException")]
    static void Escapes(int index)
    {
        try { _ = (new int[1])[index]; }
        catch (DivideByZeroException) { }
    }

    static void Set(ref int n) => n = 42;

    [ProveFails("skipped: aliased Zero exception frame field")]
    static bool AddressTaken()
    {
        int n = 0;
        try { Set(ref n); }
        catch { return false; }
        return n == 42;
    }

    [Prove]
    static bool PublicRun() => Catch.Run(Reject) is ArgumentNullException;

    [Prove]
    static bool MethodGroupInside()
    {
        try { return Catch.Run(Reject) is ArgumentNullException; }
        catch (ArgumentException) { return false; }
    }

    [Prove]
    static bool LambdaInside()
    {
        try { return Catch.Run(static () => throw new ArgumentException()) is ArgumentException; }
        catch (ArgumentException) { return false; }
    }

    [Prove]
    static bool ManyBranches(int n)
    {
        int count = 0;
        try
        {
            if ((n & 1) != 0) count++;
            if ((n & 2) != 0) count++;
            if ((n & 4) != 0) count++;
            if ((n & 8) != 0) count++;
            if ((n & 16) != 0) count++;
            if ((n & 32) != 0) count++;
            if ((n & 64) != 0) count++;
            if ((n & 128) != 0) count++;
            if ((n & 256) != 0) count++;
            if ((n & 512) != 0) count++;
            if ((n & 1024) != 0) count++;
            if ((n & 2048) != 0) count++;
            if ((n & 4096) != 0) count++;
            if ((n & 8192) != 0) count++;
            if ((n & 16384) != 0) count++;
            if ((n & 32768) != 0) count++;
            if (n < 0) Reject();
        }
        catch (ArgumentException) { return n < 0 && (count == 16) == ((n & 65535) == 65535); }
        return n >= 0 && (count == 0) == ((n & 65535) == 0);
    }

    [Prove]
    static bool CorrelatedWrite(int n)
    {
        int[] cell = new int[1];
        int saved = 0;
        try
        {
            if (n < 0)
            {
                saved = 1;
                cell[0] = 2;
            }
            else
            {
                saved = 2;
                cell[0] = 1;
            }
            Reject();
        }
        catch (ArgumentException) { return saved + cell[0] == 3 && (saved == 1) == (n < 0); }
        return false;
    }

    [ProveFails("returns false")]
    static bool WrongMergedWrite(int n)
    {
        int saved = 0;
        try
        {
            if (n < 0) saved = 1;
            if (n != 0) Reject();
        }
        catch (ArgumentException) { return saved == 0; }
        return true;
    }

    public static int Main() =>
        BoundsHandler(0) && BoundsHandler(42) && !WrongIndex(27) &&
        WriteBeforeThrow(-1) && WriteBeforeThrow(8) && !LostWrite(42) &&
        NestedFinally(0) && NestedFinally(2) && !WrongFinally(8) && !WrongRethrow(9) && PublicRun() &&
        MethodGroupInside() && LambdaInside() && ManyBranches(0) && ManyBranches(-1) &&
        ManyBranches(42) && CorrelatedWrite(-1) && CorrelatedWrite(1) && !WrongMergedWrite(-1) ? 0 : 1;
}
