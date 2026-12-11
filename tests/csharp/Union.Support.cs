// What C# 15 `union` and `closed class` need from the library, for a target
// framework that doesn't have them yet.

namespace System.Runtime.CompilerServices
{
    public interface IUnion
    {
        object Value { get; }
    }

    public sealed class UnionAttribute : Attribute { }

    public sealed class IsClosedTypeAttribute : Attribute { }
}
