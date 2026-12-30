#if CORE
namespace System { public delegate TResult Func<T, TResult>(T arg); }
namespace System.Collections.Generic { public interface IEnumerable<T> { } }
#elif LINQ
namespace System.Linq
{
    public static class Enumerable
    {
        public static bool Any<T>(Collections.Generic.IEnumerable<T> source, Func<T, bool> predicate) => false;
        public static bool All<T>(Collections.Generic.IEnumerable<T> source, Func<T, bool> predicate) => false;
    }
}
#else
using System.Linq;
sealed class ProveAttribute : System.Attribute { }

static class Scans
{
    [Prove]
    static bool StopsAtZero(float x) => Enumerable.Any(new[] { 0f, x }, y => y == 0f || (int)y >= 0);

    [Prove]
    static bool FirstRejects(float[] a) => a == null || a.Length == 0 || a[0] != 0f ||
        !Enumerable.All(a, y => y != 0f && (int)y >= 0);

    [Prove]
    static bool CastBeforeZero(float x) => Enumerable.Any(new[] { x, 0f }, y => y == 0f || (int)y >= 0);

    [Prove]
    static bool AfterNegative(float[] a) => a == null || a.Length < 2 || a[0] != -1f ||
        Enumerable.Any(a, y => y == 0f || (int)y >= 0);
}
#endif
