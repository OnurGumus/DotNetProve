// Minimal ZeroCore metadata for dispatch and array specifications.
namespace System
{
    public class Object { }
    public abstract class ValueType { }
    public struct Void { }
    public struct Boolean { }
    public struct Byte { }
    public struct Int32 { }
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
