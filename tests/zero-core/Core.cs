// Minimal ZeroCore metadata for dispatch and array specifications.
namespace System
{
    public class Object { }
    public abstract class ValueType { }
    public struct Void { }
    public struct Boolean { }
    public struct Byte { }
    public struct Int32 { }
    public struct UInt32 { }
    public struct Single { }
    public struct Double { }
    public abstract class Array { public int Length { get; } }
    public sealed class String { }
    public abstract class Attribute { }
    public abstract class Enum : ValueType { }
    public enum AttributeTargets { All = 32767 }
    public sealed class AttributeUsageAttribute : Attribute
    {
        public AttributeUsageAttribute(AttributeTargets targets) { }
        public bool AllowMultiple { get; set; }
        public bool Inherited { get; set; }
    }
}

namespace System.Runtime { internal static class Platform { } }
namespace Internal.Runtime { internal struct MethodTable { } }

// Metadata used by the synchronous Catch.Run model. The same callback IL
// is checked against a recovering core and a WASI core.
namespace System
{
    public abstract class Type { }
    public struct IntPtr { }
    public struct UIntPtr { }
    public abstract class Delegate { }
    public abstract class MulticastDelegate : Delegate { }
    public interface IAsyncResult { }
    public delegate void AsyncCallback(IAsyncResult result);
    public delegate void Action();
    public delegate T Func<T>();
    public delegate bool Predicate<T>(T value);
    public class Exception { }
    public class ArgumentException : Exception { }
    public class ArgumentNullException : ArgumentException { }
    public class ArithmeticException : Exception { }
    public class DivideByZeroException : ArithmeticException { }
    public class OverflowException : ArithmeticException { }
    public static class OperatingSystem
    {
#if WASI || WASI_RECOVERY
        public static bool IsWasi() => true;
#else
        public static bool IsWasi() => false;
#endif
    }
}

namespace System.Runtime
{
    public static partial class CatchFrames
    {
#if WASI_RECOVERY
        internal static bool SupportsWasmExceptions() => true;
#endif
        public static Exception Run() => null;
    }
}

namespace System.Diagnostics.Contracts
{
    public static class Contract
    {
        public static bool ForAll(int from, int to, System.Predicate<int> predicate) => false;
    }
}
