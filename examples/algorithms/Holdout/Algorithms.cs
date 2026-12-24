public sealed class Link
{
    public Link? Next;
}

public sealed class Tree
{
    public int Key;
    public Tree? Left, Right;
}

public static class Algorithms
{
    public static int FirstRepeat(int[] a)
    {
        for (int i = 1; i < a.Length; i++)
            if (a[i] == a[i - 1]) return i;
        return -1;
    }

    public static int LastMin(int[] a)
    {
        if (a.Length == 0) return -1;
        int best = 0;
        for (int i = 1; i < a.Length; i++)
            if (a[i] <= a[best]) best = i;
        return best;
    }

    public static int DescendingCut(int[] a, int key)
    {
        int left = 0, right = a.Length;
        while (left < right)
        {
            int mid = left + (right - left) / 2;
            if (a[mid] > key) left = mid + 1;
            else right = mid;
        }
        return left;
    }

    public static int Valley(int[] a)
    {
        if (a.Length == 0) return -1;
        int lo = 0, hi = a.Length - 1;
        while (lo < hi)
        {
            int mid = lo + (hi - lo) / 2;
            if (a[mid] > a[mid + 1]) lo = mid + 1;
            else hi = mid;
        }
        return lo;
    }

    public static int LastZero(int[] a)
    {
        for (int i = a.Length - 1; i >= 0; i--)
            if (a[i] == 0) return i;
        return -1;
    }

    public static bool Palindrome(int[] a)
    {
        int i = 0, j = a.Length - 1;
        while (i < j)
            if (a[i++] != a[j--]) return false;
        return true;
    }

    public static int CommonPrefix(int[] a, int[] b)
    {
        int i = 0;
        while (i < a.Length && i < b.Length && a[i] == b[i]) i++;
        return i;
    }

    public static bool AllEven(int[] a)
    {
        foreach (int x in a)
            if ((x & 1) != 0) return false;
        return true;
    }

    public static Link? RotateLeft(Link? head)
    {
        if (head?.Next == null) return head;
        var first = head.Next;
        var tail = first;
        while (tail.Next != null) tail = tail.Next;
        head.Next = null;
        tail.Next = head;
        return first;
    }

    public static Link? ReverseTail(Link? head)
    {
        if (head == null) return null;
        var current = head.Next;
        Link? prev = null;
        while (current != null)
        {
            var next = current.Next;
            current.Next = prev;
            prev = current;
            current = next;
        }
        head.Next = prev;
        return head;
    }

    public static Link? RemoveFirst(Link? head)
    {
        if (head == null) return null;
        var rest = head.Next;
        head.Next = null;
        return rest;
    }

    public static bool ContainsTree(Tree? root, int key)
    {
        if (root == null) return false;
        return root.Key == key || ContainsTree(root.Left, key) || ContainsTree(root.Right, key);
    }

    public static int FloorMean(int a, int b)
    {
        return (a & b) + ((a ^ b) >> 1);
    }

    public static uint UnsignedDistance(int a, int b)
    {
        return a >= b ? (uint)((long)a - b) : (uint)((long)b - a);
    }

    public static bool Overlap(int a, int b, int c, int d)
    {
        int start = a > c ? a : c;
        int end = b < d ? b : d;
        return start < end;
    }

    public static int ClampEitherOrder(int x, int a, int b)
    {
        if (a > b) (a, b) = (b, a);
        if (x < a) return a;
        return x > b ? b : x;
    }
}
