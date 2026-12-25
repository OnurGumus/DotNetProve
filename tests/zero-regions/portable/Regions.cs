using System;

sealed class ProveAttribute : Attribute { }
sealed class MustThrowAttribute : Attribute
{
    public MustThrowAttribute(Type type) { }
}
sealed class ProveFailsAttribute : Attribute
{
    public ProveFailsAttribute(string reason) { }
}

// The SDK puts parameters and locals in a shared stack frame and outlines
// the try body. The runner gives these identifiers their reserved IL names.
static unsafe class Regions
{
    ref struct _ExceptionState1_
    {
        public Exception Error;
        public int Input;
        public int Saved;
    }

    static void _Try1_(void* state)
    {
        ((_ExceptionState1_*)state)->Saved = 0;
        if (((_ExceptionState1_*)state)->Input < 0) ((_ExceptionState1_*)state)->Saved = 1;
        if (((_ExceptionState1_*)state)->Input != 0) throw new ArgumentNullException();
    }

    // Independent branches exhaust the budget if each path keeps its own frame.
    static void _Try2_(void* state)
    {
        int n = ((_ExceptionState1_*)state)->Input;
        int count = 0;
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
        ((_ExceptionState1_*)state)->Saved = count;
    }

    static void _Try3_(void* state)
    {
        ((_ExceptionState1_*)state)->Saved = Temporary.Run(static () => 17);
        _ = Temporary.Run<int>(static () => throw new ArgumentNullException());
    }

    [Prove]
    static bool TemporaryRecovery()
    {
        _ExceptionState1_ frame;
        frame.Error = Catch.ProtectRegion(&_Try3_, &frame, false);
        return (&frame)->Error is ArgumentNullException && (&frame)->Saved == 17;
    }

    [MustThrow(typeof(ArgumentNullException))]
    static int NullTemporary() => Temporary.Run<int>(null);

    [ProveFails("skipped: Zero pool observations require a sequential idle checkpoint")]
    static bool ActivePool() => Temporary.Run(static () => Arena.DebugChecks);

    [Prove]
    static bool ManyBranches(int n)
    {
        _ExceptionState1_ frame;
        frame.Input = n;
        frame.Saved = -1;
        frame.Error = Catch.ProtectRegion(&_Try2_, &frame, false);
        return (&frame)->Error == null && ((&frame)->Saved == 0) == ((n & 65535) == 0);
    }

    [Prove]
    static bool WriteBeforeThrow(int n)
    {
        _ExceptionState1_ frame;
        frame.Input = n;
        frame.Saved = -1;
        frame.Error = Catch.ProtectRegion(&_Try1_, &frame, false);
        if ((&frame)->Error is ArgumentException) return n != 0 && (&frame)->Saved == (n < 0 ? 1 : 0);
        return n == 0 && (&frame)->Saved == 0;
    }

    [ProveFails("returns false")]
    static bool LostWrite(int n)
    {
        _ExceptionState1_ frame;
        frame.Input = n;
        frame.Saved = -1;
        frame.Error = Catch.ProtectRegion(&_Try1_, &frame, false);
        return (&frame)->Error == null || (&frame)->Saved == 0;
    }
}
