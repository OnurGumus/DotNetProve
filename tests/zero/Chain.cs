using System.Collections.Generic;
using System.Linq;

static class Prove
{
    public static void Assume(bool condition) { }
    public static bool Acyclic<T>(T head, string link) => default;
    public static IEnumerable<T> Nodes<T>(T head) => default;
    public static bool SameNodes<T>(T head, IEnumerable<T> nodes) => default;
}

sealed class Chain
{
    public Chain Next;

    static Chain Reverse(Chain head)
    {
        Chain previous = null;
        while (head != null)
        {
            var next = head.Next;
            head.Next = previous;
            previous = head;
            head = next;
        }
        return previous;
    }

    [Prove]
    static bool ReverseProjection(Chain head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(Next)));
        var expected = Enumerable.Reverse(Prove.Nodes(head));
        return Prove.SameNodes(Reverse(head), expected);
    }
}
