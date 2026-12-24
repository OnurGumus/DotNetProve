using System;
using System.Runtime;

// Only the forwarding and outcome of the native trampoline are modeled.
public static unsafe class Catch
{
    public static Exception ProtectRegion(delegate*<void*, void> body, void* state, bool cleanup)
    {
        var error = Recover(body, state, true, cleanup);
#if DISCARD_WRAPPER
        return null;
#else
        return error;
#endif
    }

    static Exception Recover(delegate*<void*, void> body, void* state, bool region, bool cleanup)
    {
        CatchFrame mark;
        mark.Region = region;
#if WRONG_STATE
        CatchFrames.Run(&mark, body, null);
#else
        CatchFrames.Run(&mark, body, state);
#endif
#if DISCARD_RECOVERY
        return null;
#else
        if (mark.Exception == null) return null;
#if CLEAR_MARK
        mark = default;
#endif
        return mark.Exception;
#endif
    }
}
