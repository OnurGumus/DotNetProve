namespace System
{
    public struct UIntPtr { }
    public struct UInt16 { }
    public struct UInt32 { }
    public struct UInt64 { }
}

namespace System.Runtime
{
    public struct CatchFrame
    {
        public bool Region;
        public Exception Exception;
    }

    public static unsafe partial class CatchFrames
    {
        public static void Run(CatchFrame* frame, delegate*<void*, void> body, void* state) { }
    }
}
