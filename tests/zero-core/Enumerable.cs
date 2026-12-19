// Only the metadata is used when projecting a frozen node snapshot.
namespace System.Collections.Generic
{
    public interface IEnumerable<T> { }
}

namespace System.Linq
{
    public static class Enumerable
    {
#if !NO_REVERSE
        public static Collections.Generic.IEnumerable<T> Reverse<T>(Collections.Generic.IEnumerable<T> source) => default;
#endif
    }
}
